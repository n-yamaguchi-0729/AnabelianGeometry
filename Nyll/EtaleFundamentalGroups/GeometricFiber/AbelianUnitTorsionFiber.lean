/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Tate.FiniteTorsion
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianUnitMultiplicationCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianMultiplicationTransitions
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianMultiplicationTranslations
public import Nyll.AbelianVarieties.Tate.FullTateModule
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Mathlib.Algebra.Group.Submonoid.Defs

public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPoints
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.ProCGroups.Abelian.FullTateModule

/-!
# Actual torsion fibres of invertible multiplication covers

The indices form the multiplicative submonoid of positive integers invertible
in the ground field. The actual fibre comparison and its transition formula
work in arbitrary characteristic over a separably closed field.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry NeronModelInfra
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

namespace GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication

/-- The positive multiplication indices invertible in the ground field. -/
def unitIndices (K : Type u) [Field K] : Submonoid ℕ+ where
  carrier := {n | IsUnit ((n : ℕ) : K)}
  one_mem' := by
    change IsUnit ((1 : ℕ) : K)
    rw [Nat.cast_one]
    exact isUnit_one
  mul_mem' := by
    intro a b ha hb
    change IsUnit (((a : ℕ) * (b : ℕ) : ℕ) : K)
    rw [Nat.cast_mul]
    exact ha.mul hb

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
  (G : RelativeGroupLaw K f) (hc : G.IsCommutative)

/-- The actual multiplication cover at an allowed index. -/
def cover [IsProper f] [Smooth f] (n : unitIndices K) : FiniteEtale A :=
  G.unitMultiplicationCover hc (n.val : ℕ) n.property

/-- The allowed multiplication cover is connected when the group is geometrically connected. -/
theorem isConnected_cover [IsProper f] [Smooth f] [GeometricallyConnected f]
    (n : unitIndices K) : IsConnected (cover G hc n) :=
  G.isConnected_unitMultiplicationCover hc (n.val : ℕ) n.property

private def pointOverEquivKernelSection (a : A ⟶ A) (e : Spec (CommRingCat.of K) ⟶ A) :
    SchemeHomOver e a ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (pullback.snd a e) where
  toFun x := ⟨pullback.lift x.val (𝟙 _) (x.property.trans (Category.id_comp e).symm),
    pullback.lift_snd _ _ _⟩
  invFun z := ⟨z.val ≫ pullback.fst a e, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, z.property, Category.id_comp]⟩
  left_inv x := by
    apply Subtype.ext
    exact pullback.lift_fst _ _ _
  right_inv z := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · rw [pullback.lift_snd]
      exact z.property.symm

/-- The actual geometric fibre at the unit of the multiplication cover is
the actual torsion subgroup of algebraic points. -/
def fiberEquivTorsion [IsSepClosed K] [IsProper f] [Smooth f]
    (n : unitIndices K) :
    (FiniteEtale.fiber (G.one (𝟙 (Spec (CommRingCat.of K)))).val).obj
        (cover G hc n) ≃ ProCGroups.torsionLevel (G.AlgPoints hc K) n.val := by
  let e : Spec (CommRingCat.of K) ⟶ A := (G.one (𝟙 _)).val
  let C : FiniteEtale A := cover G hc n
  let e₁ : (FiniteEtale.fiber e).obj C ≃ SchemeHomOver e (G.schemeNsmul (n.val : ℕ)) :=
    (FiniteEtale.fiberObjEquivHom e C).trans
      (triangleEquiv e (G.schemeNsmul (n.val : ℕ))).symm
  exact (e₁.trans (pointOverEquivKernelSection (G.schemeNsmul (n.val : ℕ)) e)).trans
    (G.torsionLevelEquivSchemeKerPoints hc n.val).symm


/-- The actual multiplication map `[m]` between the multiplication covers. -/
def transition [IsProper f] [Smooth f] (n m : unitIndices K) :
    cover G hc (n * m) ⟶ cover G hc n :=
  MorphismProperty.Over.homMk (G.schemeNsmul (m.val : ℕ)) (by
    change G.schemeNsmul (m.val : ℕ) ≫ G.schemeNsmul (n.val : ℕ) =
      G.schemeNsmul ((n.val : ℕ) * (m.val : ℕ))
    rw [G.schemeNsmul_comp_schemeNsmul, Nat.mul_comm])

/-- The fibre comparison identifies the same actual scheme point, including the
transport from the scalar identity to the scheme identity. -/
theorem fiberEquivTorsion_toPoint
    [IsSepClosed K] [IsProper f] [Smooth f] (n : unitIndices K)
    (x : (FiniteEtale.fiber (G.one (𝟙 (Spec (CommRingCat.of K)))).val).obj
      (cover G hc n)) :
    (AlgPoints.toPoint (fiberEquivTorsion G hc n x).val).val =
      (FiniteEtale.fiberObjEquivHom (G.one (𝟙 (Spec (CommRingCat.of K)))).val
        (cover G hc n) x).left := by
  let e : Spec (CommRingCat.of K) ⟶ A := (G.one (𝟙 _)).val
  let p : Over.mk e ⟶ (cover G hc n).toComma :=
    FiniteEtale.fiberObjEquivHom e (cover G hc n) x
  let s : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (G.schemeKerStr (n.val : ℕ)) :=
    ⟨pullback.lift p.left (𝟙 _) (p.w.trans (Category.id_comp e).symm),
      pullback.lift_snd _ _ _⟩
  have hs : G.torsionLevelEquivSchemeKerPoints hc n.val
      (fiberEquivTorsion G hc n x) = s :=
    (G.torsionLevelEquivSchemeKerPoints hc n.val).apply_symm_apply s
  have h₁ : (AlgPoints.toPoint (fiberEquivTorsion G hc n x).val).val =
      (G.torsionLevelEquivSchemeKerPoints hc n.val
        (fiberEquivTorsion G hc n x)).val ≫
        pullback.fst (G.schemeNsmul (n.val : ℕ)) e :=
    (G.torsionLevelEquivSchemeKerPoints_comp_fst hc n.val _).symm
  have h₂ : (G.torsionLevelEquivSchemeKerPoints hc n.val
      (fiberEquivTorsion G hc n x)).val ≫
      pullback.fst (G.schemeNsmul (n.val : ℕ)) e =
      s.val ≫ pullback.fst (G.schemeNsmul (n.val : ℕ)) e :=
    congrArg (fun q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (G.schemeKerStr (n.val : ℕ)) => q.val ≫ pullback.fst (G.schemeNsmul (n.val : ℕ)) e) hs
  have h₃ : s.val ≫ pullback.fst (G.schemeNsmul (n.val : ℕ)) e = p.left :=
    pullback.lift_fst p.left (𝟙 (Spec (CommRingCat.of K)))
      (p.w.trans (Category.id_comp e).symm)
  exact h₁.trans (h₂.trans h₃)

/-- The actual geometric-fibre map of `[m]` is exactly the full Tate transition. -/
theorem fiberEquivTorsion_transition
    [IsSepClosed K] [IsProper f] [Smooth f] (n m : unitIndices K)
    (x : (FiniteEtale.fiber (G.one (𝟙 (Spec (CommRingCat.of K)))).val).obj
      (cover G hc (n * m))) :
    fiberEquivTorsion G hc n
        ((FiniteEtale.fiber (G.one (𝟙 (Spec (CommRingCat.of K)))).val).map
          (transition G hc n m) x) =
      ProCGroups.torsionTransition (G.AlgPoints hc K) n.val m.val
        (fiberEquivTorsion G hc (n * m) x) := by
  apply Subtype.ext
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  change (AlgPoints.toPoint (fiberEquivTorsion G hc n
      ((FiniteEtale.fiber (G.one (𝟙 (Spec (CommRingCat.of K)))).val).map
        (transition G hc n m) x)).val).val =
    (AlgPoints.toPoint ((m.val : ℕ) •
      (fiberEquivTorsion G hc (n * m) x).val)).val
  rw [AlgPoints.toPoint_nsmul, nsmul_point_coe,
    fiberEquivTorsion_toPoint G,
    fiberEquivTorsion_toPoint G]
  exact (congrArg (fun h => h.left)
    (FiniteEtale.fiberObjEquivHom_naturality
      (G.one (𝟙 (Spec (CommRingCat.of K)))).val
      (transition G hc n m) x)).symm

/-- Translation by an actual torsion section is a deck automorphism of the allowed cover. -/
def translation [IsProper f] [Smooth f] (n : unitIndices K)
    (t : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (ht : G.IsTorsionPoint (𝟙 _) (n.val : ℕ) t) : Aut (cover G hc n) :=
  Aut.of (MorphismProperty.Over.isoMk (G.sectionTranslationIso t)
    (G.translate_comp_schemeNsmul hc (n.val : ℕ) t ht))

/-- Every allowed actual torsion group is finite over any field. -/
theorem finite_torsionLevel [IsProper f] [Smooth f]
    (n : unitIndices K) : Finite (ProCGroups.torsionLevel (G.AlgPoints hc K) n.val) :=
  G.finite_torsionLevel_of_isUnit hc K n.val n.property

end GoodReductionJacobian.RelativeGroupLaw.UnitMultiplication
