/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Nyll.EtaleFundamentalGroups.FiniteEtale.GaloisCategory
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.FiniteEtale.PointSections
import StacksFrontier.FieldTheory.Normal.RestrictLift

/-!
# Field automorphisms acting on finite étale points

The existing action on actual over-points and their algebra maps identifies the
two presentations of field-valued points. A single simple separable extension
detects the action on each element of the field.
-/

@[expose] public section

noncomputable section

open CategoryTheory

variable {k K : Type*} [Field k] [Field K] [Algebra k K] in
instance (L : Type*) [Semiring L] [Algebra k L] :
    MulAction (K ≃ₐ[k] K) (L →ₐ[k] K) :=
  MulAction.ofEndHom
    { toFun := fun g f => g.toAlgHom.comp f
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

variable {k K : Type*} [Field k] [Field K] [Algebra k K] in
instance (L : Type*) [Field L] [Algebra k L] [Algebra L K] [IsScalarTower k L K]
    [Normal k L] [Normal k K] : MulAction.IsPretransitive (K ≃ₐ[k] K) (L →ₐ[k] K) := by
  constructor
  intro x y
  have hrestrict (e : L →ₐ[k] K) (z : L) :
      algebraMap L K (e.restrictNormal' L z) = e z := by
    change algebraMap L K (e.restrictNormal L z) = e z
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      e.restrictNormal_commutes L z
  let xL := x.restrictNormal' L
  let yL := y.restrictNormal' L
  let τ := xL.symm.trans yL
  obtain ⟨g, hg⟩ := AlgHom.exists_algEquiv_extending_of_normal
    ((IsScalarTower.toAlgHom k L K).comp τ.toAlgHom)
  refine ⟨g, AlgHom.ext fun z => ?_⟩
  change g (x z) = y z
  calc
    g (x z) = g (algebraMap L K (xL z)) := congrArg g (hrestrict x z).symm
    _ = algebraMap L K (yL (xL.symm (xL z))) := hg (xL z)
    _ = y z := by rw [AlgEquiv.symm_apply_apply, hrestrict y z]

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

scoped notation3:arg "ξ " k:arg K:arg => Spec.algebraMap k K

scoped notation3:arg "fib " k:arg K:arg => FiniteEtale.fiber (Spec.algebraMap k K)

/-- A field automorphism gives an actual endomorphism of the geometric point over the base. -/
noncomputable def fieldPointEnd (g : K ≃ₐ[k] K) : Over.mk (ξ k K) ⟶ Over.mk (ξ k K) :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    have h : CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom g.toRingHom =
        CommRingCat.ofHom (algebraMap k K) := CommRingCat.hom_ext g.toAlgHom.comp_algebraMap
    exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map h))

/-- Automorphisms of the field act on points of any scheme over the base field. -/
@[instance_reducible] def fieldPointMulAction (Y : Over (Spec (.of k))) :
    MulAction (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ Y) :=
  have hOne : fieldPointEnd k K 1 = 𝟙 (Over.mk (ξ k K)) := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ((1 : K ≃ₐ[k] K).toRingHom)) = 𝟙 (Spec (.of K))
    exact Spec.map_eq_id.mpr (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have hMul (g h : K ≃ₐ[k] K) :
      fieldPointEnd k K (g * h) = fieldPointEnd k K g ≫ fieldPointEnd k K h := by
    apply Over.OverMorphism.ext
    calc
      Spec.map (CommRingCat.ofHom (g * h).toRingHom) =
          Spec.map (CommRingCat.ofHom h.toRingHom ≫ CommRingCat.ofHom g.toRingHom) :=
        congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => AlgEquiv.mul_apply g h a))
      _ = _ := Spec.map_comp _ _
  MulAction.ofEndHom
    { toFun := fun g x => fieldPointEnd k K g ≫ x
      map_one' := funext fun x => (congrArg (· ≫ x) hOne).trans (Category.id_comp x)
      map_mul' := fun g h => funext fun x =>
        (congrArg (· ≫ x) (hMul g h)).trans (Category.assoc _ _ _) }

/-- The action is precomposition by the spectrum of the automorphism. -/
theorem fieldPointMulAction_left (Y : Over (Spec (.of k))) (g : K ≃ₐ[k] K)
    (x : Over.mk (ξ k K) ⟶ Y) :
    let _ := fieldPointMulAction k K Y
    (g • x).left = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ x.left :=
  rfl

variable (X : FiniteEtale (Spec (.of k)))

instance : MulAction (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ X.toComma) :=
  fieldPointMulAction k K X.toComma

/-- The field action precomposes the point with the spectrum of the automorphism. -/
@[simp]
theorem algEquiv_smul_hom (g : K ≃ₐ[k] K) (x : Over.mk (ξ k K) ⟶ X.toComma) :
    (g • x).left = Spec.map (CommRingCat.ofHom (g : K →+* K)) ≫ x.left :=
  fieldPointMulAction_left k K X.toComma g x

scoped instance : TopologicalSpace (Over.mk (ξ k K) ⟶ X.toComma) := ⊥

/-- The section-algebra map of a point intertwines both field actions. -/
theorem pointHomAlgEquiv_smul (g : K ≃ₐ[k] K) (x : Over.mk (ξ k K) ⟶ X.toComma) :
    pointHomAlgEquiv k K X (g • x) = g • pointHomAlgEquiv k K X x := by
  have h : g • x = mapPointHom k K g X x :=
    Over.OverMorphism.ext (algEquiv_smul_hom k K X g x)
  rw [h]
  exact pointHomAlgEquiv_mapPointHom k K g X x

/-- A field automorphism fixing the points of every finite étale scheme is trivial. -/
theorem eq_one_of_smul_eq [Algebra.IsSeparable k K] (g : K ≃ₐ[k] K)
    (H : ∀ (X : FiniteEtale (Spec (.of k))) (x : Over.mk (ξ k K) ⟶ X.toComma),
      g • x = x) : g = 1 := by
  apply AlgEquiv.ext
  intro x
  have hx : _root_.IsIntegral k x := Algebra.IsSeparable.isIntegral k x
  let P := minpoly k x
  let L := AdjoinRoot P
  let : Fact (Irreducible P) := ⟨minpoly.irreducible hx⟩
  let : Field L := AdjoinRoot.instField
  let : Module.Finite k L := (minpoly.monic hx).finite_adjoinRoot
  have hroot : P.eval₂ (algebraMap k K) x = 0 := by
    simpa only [Polynomial.aeval_def] using minpoly.aeval k x
  let e : L →ₐ[k] K := AdjoinRoot.liftAlgHom P (Algebra.ofId k K) x hroot
  have he : e (AdjoinRoot.root P) = x := AdjoinRoot.liftAlgHom_root P (Algebra.ofId k K) x hroot
  let : Algebra.IsSeparable k L := Algebra.IsSeparable.of_algHom k K e
  let : Algebra.Etale k L :=
    ⟨.of_isSeparable k L, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let : IsFiniteEtale (ξ k L) :=
    IsFiniteEtale.SpecMap_iff.mpr
      (RingHom.finiteEtale_algebraMap_iff.mpr ⟨inferInstance, inferInstance⟩)
  let X := FiniteEtale.mk (ξ k L)
  let φ : CommRingCat.of L ⟶ CommRingCat.of K := CommRingCat.ofHom e.toRingHom
  have hφ : CommRingCat.ofHom (algebraMap k L) ≫ φ =
      CommRingCat.ofHom (algebraMap k K) := CommRingCat.hom_ext e.comp_algebraMap
  let y : Over.mk (ξ k K) ⟶ X.toComma := Over.homMk (Spec.map φ)
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map hφ))
  have hy : y.left = Spec.map φ := rfl
  have hfixed : φ ≫ CommRingCat.ofHom g.toRingHom = φ := by
    have h := congrArg
      (fun z : Over.mk (ξ k K) ⟶ X.toComma =>
        Spec.preimage (R := CommRingCat.of L) (S := CommRingCat.of K) z.left) (H X y)
    rw [algEquiv_smul_hom, hy] at h
    erw [← Spec.map_comp, Spec.preimage_map, Spec.preimage_map] at h
    exact h
  have hEval : g (e (AdjoinRoot.root P)) = e (AdjoinRoot.root P) :=
    ConcreteCategory.congr_hom hfixed (AdjoinRoot.root P)
  change g x = x
  simpa only [he] using hEval

end AlgebraicGeometry.FiniteEtale
