/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.GaloisCategory
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointAction
public import Nyll.SchemeTheory.FiniteEtale.PointSections
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.FiniteEtale.Geometry

/-!
# Geometric fibers and field-valued points

This module identifies geometric fibers of finite étale schemes with morphisms
from the field point and with algebra homomorphisms from their section rings.
-/

@[expose] public section

universe u

open CategoryTheory PreGaloisCategory


namespace AlgebraicGeometry

namespace FiniteEtale

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  («ξ» : Spec (.of Ω) ⟶ S)

/-- The identity finite étale cover of the spectrum of a field. -/
noncomputable def fieldIdentityCover (Ω : Type u) [Field Ω] :
    FiniteEtale (Spec (.of Ω)) :=
  let : IsFiniteEtale (𝟙 (Spec (.of Ω))) :=
    IsFiniteEtale.of_stacks (MorphismProperty.id_mem finiteEtale _)
  FiniteEtale.mk (𝟙 (Spec (.of Ω)))

/-- A finite étale scheme over a separably closed field is determined by its finite
set of points. Evaluation on the unique point of the identity cover represents that set. -/
noncomputable def pointsEquivHomFromIdentity
    (Z : FiniteEtale (Spec (.of Ω))) : (forgetScheme Ω).obj Z ≃ (fieldIdentityCover Ω ⟶ Z) where
  toFun z := (forgetScheme Ω).preimage (FintypeCat.homMk fun _ => z)
  invFun f := (forgetScheme Ω).map f (IsLocalRing.closedPoint Ω)
  left_inv z := by
    simp only [Functor.map_preimage]
    rfl
  right_inv f := by
    apply (forgetScheme Ω).map_injective
    rw [Functor.map_preimage]
    apply FintypeCat.hom_ext
    intro z
    exact congrArg ((forgetScheme Ω).map f)
      (Subsingleton.elim (α := ↥(Spec (.of Ω))) (IsLocalRing.closedPoint Ω) z)

/-- Lift a morphism from the chosen field point to a section of the pulled-back cover. -/
noncomputable def liftFieldPoint (X : FiniteEtale S) (x : Over.mk «ξ» ⟶ X.toComma) :
    fieldIdentityCover Ω ⟶ (pullback «ξ»).obj X :=
  MorphismProperty.Over.homMk
    (Limits.pullback.lift x.left (𝟙 (Spec (.of Ω))) (x.w.trans (Category.id_comp «ξ»).symm))
    (Limits.pullback.lift_snd _ _ _)

omit [IsSepClosed Ω] in
/-- The first projection of the lift is the original morphism to the cover. -/
@[reassoc]
theorem liftFieldPoint_fst (X : FiniteEtale S) (x : Over.mk «ξ» ⟶ X.toComma) :
    (liftFieldPoint «ξ» X x).left ≫ Limits.pullback.fst X.hom «ξ» = x.left :=
  Limits.pullback.lift_fst _ _ _

omit [IsSepClosed Ω] in
/-- The second projection of the lift is the identity of the chosen field point. -/
theorem liftFieldPoint_snd (X : FiniteEtale S) (x : Over.mk «ξ» ⟶ X.toComma) :
    (liftFieldPoint «ξ» X x).left ≫ Limits.pullback.snd X.hom «ξ» = 𝟙 (Spec (.of Ω)) :=
  Limits.pullback.lift_snd _ _ _

omit [IsSepClosed Ω] in
private theorem liftFieldPoint_naturality {X Y : FiniteEtale S}
    (f : X ⟶ Y) (x : Over.mk «ξ» ⟶ X.toComma) :
    liftFieldPoint «ξ» X x ≫ (pullback «ξ»).map f = liftFieldPoint «ξ» Y (x ≫ f.hom) := by
  have hFst : ((pullback «ξ»).map f).left ≫ Limits.pullback.fst Y.hom «ξ» =
      Limits.pullback.fst X.hom «ξ» ≫ f.left :=
    finiteEtaleBaseChange_map_left_fst «ξ» ((equivStacks S).functor.map f)
  have hSnd : ((pullback «ξ»).map f).left ≫ Limits.pullback.snd Y.hom «ξ» =
      Limits.pullback.snd X.hom «ξ» := MorphismProperty.Over.w ((pullback «ξ»).map f)
  apply MorphismProperty.Over.Hom.ext
  apply Limits.pullback.hom_ext
  · change ((liftFieldPoint «ξ» X x).left ≫ ((pullback «ξ»).map f).left) ≫
        Limits.pullback.fst Y.hom «ξ» =
      (liftFieldPoint «ξ» Y (x ≫ f.hom)).left ≫ Limits.pullback.fst Y.hom «ξ»
    erw [Category.assoc, hFst, liftFieldPoint_fst_assoc, liftFieldPoint_fst]
    rfl
  · change ((liftFieldPoint «ξ» X x).left ≫ ((pullback «ξ»).map f).left) ≫
        Limits.pullback.snd Y.hom «ξ» =
      (liftFieldPoint «ξ» Y (x ≫ f.hom)).left ≫ Limits.pullback.snd Y.hom «ξ»
    erw [Category.assoc, hSnd, liftFieldPoint_snd, liftFieldPoint_snd]

/-- Pullback sections of a cover are exactly the lifts of the field point to that cover. -/
noncomputable def identityCoverHomEquivOverHom (X : FiniteEtale S) :
    (fieldIdentityCover Ω ⟶ (pullback «ξ»).obj X) ≃ (Over.mk «ξ» ⟶ X.toComma) where
  toFun z := Over.homMk (z.left ≫ Limits.pullback.fst X.hom «ξ») (by
    change (z.left ≫ Limits.pullback.fst X.hom «ξ») ≫ X.hom = «ξ»
    erw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    change (z.left ≫ ((pullback «ξ»).obj X).hom) ≫ «ξ» = «ξ»
    erw [MorphismProperty.Over.w z]
    exact Category.id_comp «ξ»)
  invFun := liftFieldPoint «ξ» X
  left_inv z := by
    apply MorphismProperty.Over.Hom.ext
    apply Limits.pullback.hom_ext
    · exact liftFieldPoint_fst «ξ» X _
    · exact (liftFieldPoint_snd «ξ» X _).trans (MorphismProperty.Over.w z).symm
  right_inv x := Over.OverMorphism.ext (liftFieldPoint_fst «ξ» X x)

/-- Identify points of the finite étale fiber with exactly the corresponding lifts of
the chosen geometric point in the over category. -/
noncomputable def fiberObjEquivHom (X : FiniteEtale S) :
    (fiber «ξ»).obj X ≃ (Over.mk «ξ» ⟶ X.toComma) :=
  (pointsEquivHomFromIdentity ((pullback «ξ»).obj X)).trans
    (identityCoverHomEquivOverHom «ξ» X)

/-- The pullback lift and evaluation description is natural in the finite étale cover. -/
@[simp]
lemma fiberObjEquivHom_symm_naturality {X Y : FiniteEtale S} (f : X ⟶ Y) (x) :
    (fiber «ξ»).map f ((fiberObjEquivHom «ξ» X).symm x) =
      (fiberObjEquivHom «ξ» Y).symm (x ≫ f.hom) := by
  change ((forgetScheme Ω).map (liftFieldPoint «ξ» X x) ≫
      (forgetScheme Ω).map ((pullback «ξ»).map f)) (IsLocalRing.closedPoint Ω) =
    (forgetScheme Ω).map (liftFieldPoint «ξ» Y (x ≫ f.hom)) (IsLocalRing.closedPoint Ω)
  rw [← Functor.map_comp, liftFieldPoint_naturality]

@[reassoc]
lemma fiberObjEquivHom_naturality {X Y : FiniteEtale S} (f : X ⟶ Y) (x) :
    (fiberObjEquivHom «ξ» X x) ≫ f.hom = fiberObjEquivHom «ξ» Y ((fiber «ξ»).map f x) := by
  apply (fiberObjEquivHom «ξ» Y).symm_apply_eq.mp
  rw [← fiberObjEquivHom_symm_naturality, Equiv.symm_apply_apply]

/-- The inverse comparison sends an over-morphism to the point where its pullback section
meets the closed point of the field spectrum. -/
noncomputable
def fiberIsoCoyoneda :
    fiber «ξ» ⋙ CategoryTheory.forget FintypeCat ≅ forget _ ⋙ coyoneda.obj ⟨Over.mk «ξ»⟩ :=
  (NatIso.ofComponents
    (F := forget S ⋙ coyoneda.obj ⟨Over.mk «ξ»⟩)
    (G := fiber «ξ» ⋙ CategoryTheory.forget FintypeCat)
    (fun X => by
      change (Over.mk «ξ» ⟶ X.toComma) ≅ ((fiber «ξ»).obj X : Type u)
      exact (fiberObjEquivHom «ξ» X).symm.toIso)
    (fun {X Y} f => by
      ext x
      exact (fiberObjEquivHom_symm_naturality «ξ» f x).symm)).symm

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

variable (X : FiniteEtale (Spec (.of k)))

noncomputable instance (X : FiniteEtale (Spec (.of k))) [IsSepClosed K] :
    MulAction (K ≃ₐ[k] K) ((fib k K).obj X) :=
  MulAction.compHom ((fib k K).obj X)
    ((fiberObjEquivHom (ξ k K) X).symm.permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ X.toComma)))

/-- The fiber-to-lift equivalence intertwines the two actions of field automorphisms. -/
theorem fiberObjEquivHom_smul [IsSepClosed K] (g : K ≃ₐ[k] K)
    (x : (fib k K).obj X) :
    fiberObjEquivHom (ξ k K) X (g • x) = g • fiberObjEquivHom (ξ k K) X x :=
  (fiberObjEquivHom (ξ k K) X).apply_symm_apply (g • fiberObjEquivHom (ξ k K) X x)

/-- The fiber action is obtained by applying the field action to the lift and evaluating back
in the fiber. -/
lemma algEquiv_smul_fiber_def [IsSepClosed K] (g : K ≃ₐ[k] K) (x : (fib k K).obj X) :
    g • x = (fiberObjEquivHom (ξ k K) X).symm (g • fiberObjEquivHom (ξ k K) X x) :=
  (fiberObjEquivHom (ξ k K) X).eq_symm_apply.mpr
    (fiberObjEquivHom_smul k K X g x)

lemma isField_of_isConnected (X : FiniteEtale (Spec (.of k))) [IsConnected X] :
    IsField Γ(X.left, ⊤) := by
  have : ConnectedSpace (Spec Γ(X.left, ⊤)) :=
    X.left.isoSpec.hom.homeomorph.connectedSpace_iff.mp (connectedSpace_left_of_isConnected X)
  have : _root_.IsReduced Γ(X.left, ⊤) :=
    Algebra.FormallyUnramified.isReduced_of_field k Γ(X.left, ⊤)
  have : IsArtinianRing Γ(X.left, ⊤) := IsArtinianRing.of_finite k Γ(X.left, ⊤)
  have : PreconnectedSpace (PrimeSpectrum Γ(X.left, ⊤)) := by
    change PreconnectedSpace (Spec Γ(X.left, ⊤))
    infer_instance
  have : Nontrivial Γ(X.left, ⊤) := PrimeSpectrum.nontrivial
    (Classical.choice (inferInstance : Nonempty (Spec Γ(X.left, ⊤))))
  exact PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
    subsingleton_of_preconnected_totallyDisconnected

noncomputable instance (X : FiniteEtale (Spec (.of k))) [IsConnected X] : Field Γ(X.left, ⊤) :=
  (isField_of_isConnected _ X).toField


instance : ContinuousSMul (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ X.toComma) := by
  let : DiscreteTopology (Over.mk (ξ k K) ⟶ X.toComma) :=
    discreteTopology_bot _
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  let φ : Γ(X.left, ⊤) →ₐ[k] K := pointHomAlgEquiv k K X x
  have hfinite : Module.Finite k φ.range :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  let E := Algebra.IsAlgebraic.toIntermediateField φ.range
  have : FiniteDimensional k E := hfinite
  apply Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) ?_ E.fixingSubgroup_isOpen
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  apply (pointHomAlgEquiv k K X).injective
  rw [pointHomAlgEquiv_smul]
  apply AlgHom.ext
  intro a
  exact (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (φ a) (φ.mem_range_self a)

/-- Deck automorphisms act transitively on the embeddings of the section field.
Thus, in an algebraic closure, all embeddings take values in the same intermediate field. -/
instance isGalois_of_isGalois (X : FiniteEtale (Spec (.of k))) [IsGalois X] :
    IsGalois k Γ(X.left, ⊤) := by
  let A := Γ(X.left, ⊤)
  let L := AlgebraicClosure k
  let F := fib k L
  let e : F.obj X ≃ (A →ₐ[k] L) :=
    (fiberObjEquivHom (ξ k L) X).trans (pointHomAlgEquiv k L X)
  let a : F.obj X := Classical.choice inferInstance
  let ι : A →ₐ[k] L := e a
  let B : IntermediateField k L := ι.fieldRange
  let E : A ≃ₐ[k] B := AlgEquiv.ofInjectiveField ι
  let : Normal k B := by
    apply IntermediateField.normal_iff_forall_fieldRange_le.mpr
    intro ψ y hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := E.surjective z
    let φ : A →ₐ[k] L := ψ.comp E.toAlgHom
    let σ := (evaluationEquivOfIsGalois F X a).symm (e.symm φ)
    have hσ : F.map σ.asIso.hom a = e.symm φ :=
      evaluationEquivOfIsGalois_symm_fiber F X a (e.symm φ)
    have hφ : φ = ι.comp (sectionsAlgHom k σ.asIso.hom) := calc
      φ = e (e.symm φ) := (e.apply_symm_apply φ).symm
      _ = e (F.map σ.asIso.hom a) := congrArg e hσ.symm
      _ = ι.comp (sectionsAlgHom k σ.asIso.hom) := by
        change pointHomAlgEquiv k L X
            (fiberObjEquivHom (ξ k L) X (F.map σ.asIso.hom a)) = _
        rw [← fiberObjEquivHom_naturality]
        exact pointHomAlgEquiv_naturality k L σ.asIso.hom (fiberObjEquivHom (ξ k L) X a)
    refine ⟨sectionsAlgHom k σ.asIso.hom x, ?_⟩
    exact (DFunLike.congr_fun hφ x).symm
  exact { to_isSeparable := Algebra.FormallyUnramified.isSeparable k A
          to_normal := Normal.of_algEquiv E.symm }

instance [IsGalois k K] (X : FiniteEtale (Spec (.of k))) [IsGalois X] :
    MulAction.IsPretransitive (K ≃ₐ[k] K) (Over.mk (ξ k K) ⟶ X.toComma) := by
  classical
  by_cases h : Nonempty (Over.mk (ξ k K) ⟶ X.toComma)
  · let e := pointHomAlgEquiv k K X
    let : Algebra Γ(X.left, ⊤) K := (e (Classical.choice h)).toAlgebra
    let a : (Over.mk (ξ k K) ⟶ X.toComma) →[K ≃ₐ[k] K] (Γ(X.left, ⊤) →ₐ[k] K) :=
      { toFun := e
        map_smul' := pointHomAlgEquiv_smul k K X }
    exact (MulAction.isPretransitive_congr (f := a) Function.surjective_id e.bijective).mpr
      inferInstance
  · exact ⟨fun x _ ↦ (h ⟨x⟩).elim⟩


instance [IsSepClosed K] : IsNaturalSMul (fib k K) (K ≃ₐ[k] K) where
  naturality := by
    intro g X Y f x
    let lift := fiberObjEquivHom (ξ k K) X x
    have h : (g • lift) ≫ f.hom = g • (lift ≫ f.hom) :=
      Category.assoc (fieldPointEnd k K g) lift f.hom
    rw [algEquiv_smul_fiber_def k K X g x, fiberObjEquivHom_symm_naturality,
      h, fiberObjEquivHom_naturality,
      ← algEquiv_smul_fiber_def k K Y g ((fib k K).map f x)]

variable [IsSepClosure k K]

instance :
    let _ : IsSepClosed K := IsSepClosure.sep_closed k
    IsFundamentalGroup (fib k K) (K ≃ₐ[k] K) := by
  intro closureIsSepClosed
  exact {
    toIsNaturalSMul := inferInstance
    continuous_smul X := by
      rw [continuousSMul_iff_stabilizer_isOpen]
      intro x
      let e := fiberObjEquivHom (ξ k K) X
      let : DiscreteTopology (Over.mk (ξ k K) ⟶ X.toComma) :=
        discreteTopology_bot _
      have h : MulAction.stabilizer (K ≃ₐ[k] K) x =
          MulAction.stabilizer (K ≃ₐ[k] K) (e x) := by
        ext g
        simp only [MulAction.mem_stabilizer_iff]
        rw [← fiberObjEquivHom_smul k K X]
        exact e.injective.eq_iff.symm
      rw [h]
      exact stabilizer_isOpen (K ≃ₐ[k] K) (e x)
    transitive_of_isGalois X _ := by
      let e := fiberObjEquivHom (ξ k K) X
      let a : (fib k K).obj X →[K ≃ₐ[k] K] (Over.mk (ξ k K) ⟶ X.toComma) :=
        { toFun := e
          map_smul' := fiberObjEquivHom_smul k K X }
      exact (MulAction.isPretransitive_congr (f := a) Function.surjective_id e.bijective).mpr
        inferInstance
    non_trivial' g H := by
      apply eq_one_of_smul_eq k K g
      intro X x
      obtain ⟨a, rfl⟩ := (fiberObjEquivHom (ξ k K) X).surjective x
      rw [← fiberObjEquivHom_smul, H X a]
  }

end FiniteEtale

end AlgebraicGeometry
