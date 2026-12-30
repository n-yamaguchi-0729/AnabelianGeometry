/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Deformation.SquareZeroDeformation
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover

/-! # The kernel of restriction from dual numbers -/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

section Thickening

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- Reduction of the dual numbers. -/
abbrev dualNumberReduction : Spec (.of A) ⟶ Spec (.of (DualNumber A)) :=
  SquareZero.spectrumMap (TrivSqZeroExt.fstHom R A A)

theorem dualNumberReduction_comp_specMap :
    dualNumberReduction R A ≫ Scheme.TwoAffineOpenCover.specMap R (DualNumber A)
      = Scheme.TwoAffineOpenCover.specMap R A :=
  SquareZero.spectrumMap_over (TrivSqZeroExt.fstHom R A A)

/-- Reduction as a morphism over the base. -/
abbrev dualNumberReductionOver :
    SchemeHomOver (Scheme.TwoAffineOpenCover.specMap R A)
      (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)) :=
  ⟨_, dualNumberReduction_comp_specMap R A⟩

private theorem factor_projection {k : Type u} [Field k] (g : DualNumber A →+* k) :
    (g.comp (algebraMap A (DualNumber A))).comp (TrivSqZeroExt.fstHom R A A).toRingHom = g := by
  apply DualNumber.ringHom_ext
  · exact RingHom.ext fun _ => rfl
  · change g (algebraMap A (DualNumber A) (DualNumber.eps : DualNumber A).fst) = g DualNumber.eps
    rw [DualNumber.fst_eps, map_zero, map_zero]
    exact (mul_self_eq_zero.mp ((map_mul g _ _).symm.trans
      ((congrArg g DualNumber.eps_mul_eps).trans (map_zero g)))).symm

theorem dualNumberReduction_catches_geometric_points
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ Spec (.of (DualNumber A))) :
    ∃ s₀ : Spec (.of k) ⟶ Spec (.of A), s₀ ≫ dualNumberReduction R A = s := by
  obtain ⟨h, rfl⟩ := Spec.map_surjective s
  let a := CommRingCat.ofHom (h.hom.comp (algebraMap A (DualNumber A)))
  let p := CommRingCat.ofHom (TrivSqZeroExt.fstHom R A A).toRingHom
  have ha : p ≫ a = h := CommRingCat.hom_ext (factor_projection R A h.hom)
  exact ⟨Spec.map a, (Spec.map_comp p a).symm.trans (congrArg Spec.map ha)⟩

end Thickening

section Kernel

variable {R : Type u} [CommRing R] {C : Scheme.{u}}
variable (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)
variable (A : Type u) [CommRing A] [Algebra R A]

/-- Underlying type of the rigidified kernel. -/
def RigKerDualNumber.Carrier : Type (u + 1) :=
  TrivialRestriction c ε (dualNumberReductionOver R A)

instance RigKerDualNumber.setoid : Setoid (RigKerDualNumber.Carrier c ε A) :=
  (isIsomorphicSetoid _).comap (fun M : RigKerDualNumber.Carrier c ε A => M.val.L)

/-- The rigidified kernel over the dual numbers. -/
def RigKerDualNumber : Type (u + 1) := Quotient (RigKerDualNumber.setoid c ε A)

theorem RigKerDualNumber.tensor_mem (M N : RigKerDualNumber.Carrier c ε A) :
    Nonempty (((M.val.tensor N.val).pullbackAlong (dualNumberReductionOver R A)).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) (Scheme.TwoAffineOpenCover.specMap R A)).L) :=
  by
    let j := dualNumberReductionOver R A
    let e := RigidifiedLineBundle.nonempty_tensor_pullbackAlong_iso j M.val N.val
    let u₀ := RigidifiedLineBundle.unit (c := c) (ε := ε) (Scheme.TwoAffineOpenCover.specMap R A)
    have h := RigidifiedLineBundle.tensor_congr (L := M.val.pullbackAlong j)
      (L' := u₀) (M := N.val.pullbackAlong j) (M' := u₀) M.property N.property
    obtain ⟨i⟩ := e
    obtain ⟨u⟩ := h
    exact ⟨i ≪≫ u ≪≫ ρ_ _⟩

theorem RigKerDualNumber.unit_mem :
    Nonempty (((RigidifiedLineBundle.unit (c := c) (ε := ε)
        (Scheme.TwoAffineOpenCover.specMap R (DualNumber A))).pullbackAlong
          (dualNumberReductionOver R A)).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) (Scheme.TwoAffineOpenCover.specMap R A)).L) :=
  ⟨Scheme.Modules.pullbackUnitIso (baseChangeSnd c (dualNumberReductionOver R A))⟩

/-- Representative of the product. -/
def RigKerDualNumber.productRep
  (M N : RigKerDualNumber.Carrier c ε A) : RigKerDualNumber.Carrier c ε A :=
  ⟨M.val.tensor N.val, RigKerDualNumber.tensor_mem c ε A M N⟩

/-- Multiplication on the kernel. -/
def RigKerDualNumber.mul : RigKerDualNumber c ε A → RigKerDualNumber c ε A →
  RigKerDualNumber c ε A :=
  Quotient.map₂ (RigKerDualNumber.productRep c ε A) (by
    intro M M' hM N N' hN
    exact RigidifiedLineBundle.tensor_congr
      (L := M.val) (L' := M'.val) (M := N.val) (M' := N'.val) hM hN)

/-- The identity of the kernel. -/
def RigKerDualNumber.one : RigKerDualNumber c ε A :=
  let neutral : RigKerDualNumber.Carrier c ε A :=
    ⟨RigidifiedLineBundle.unit (Scheme.TwoAffineOpenCover.specMap R (DualNumber A)),
      RigKerDualNumber.unit_mem c ε A⟩
  Quotient.mk _ neutral

end Kernel

end AlgebraicGeometry.RelPicard

end
