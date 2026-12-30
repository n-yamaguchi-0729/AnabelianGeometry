/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Pointed
public import Nyll.NeukirchUchida.Horizontal.LevelIso

/-! # Evaluating reconstruction on outer classes and at finite levels -/

public section

namespace Nyll.NeukirchUchida.Pointed

open IntermediateField Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] (p : Pointed K L A B) (φ : Gal(A/K) ≃ₜ* Gal(B/L))

section Outer

variable [CharZero K] [CharZero L] [IsSepClosure K A] [IsSepClosure L B]
    [Algebra.EssFiniteType ℚ K]

/-- The reconstructed base map represents exactly the class of the input. -/
@[simp]
theorem outerEquiv_base :
    p.outerEquiv (p.base φ) = Quotient.mk (outerSetoid _ _) φ := by
  change toOuter A B (p.base φ) = _
  rw [toOuter_eq _ (p.lift φ) (p.lift_algebraMap φ), p.conjugation_lift]

/-- Evaluate the inverse of the outer correspondence on a representative. -/
@[simp]
theorem outerEquiv_symm_mk :
    p.outerEquiv.symm (Quotient.mk (outerSetoid _ _) φ) = p.base φ :=
  p.outerEquiv.symm_apply_eq.mpr (p.outerEquiv_base φ).symm

end Outer

variable [IsGalois K A] [IsGalois L B] (H : OpenSubgroup Gal(A/K))

/-- Restricting the reconstructed isomorphism gives the prescribed
isomorphism of absolute Galois groups over the fixed fields. -/
theorem conjugation_level :
    conjugation (fixedFieldEquiv φ (p.lift φ) (p.apply φ) H.toSubgroup)
      (p.lift φ) (fun b ↦ (coe_fixedFieldEquiv_apply φ _ (p.apply φ) H.toSubgroup b).symm) =
        levelIso φ H := by
  ext g b
  exact (p.apply φ (Detection.openGroupEquiv H g).val b).symm

variable (q : Pointed (fixedField H.toSubgroup) (imageFixedField φ H) A B)

/-- Reconstructing after restriction gives the same lift of closures. -/
theorem lift_levelIso : q.lift (levelIso φ H) = p.lift φ := by
  rw [← p.conjugation_level]
  exact q.lift_conjugation _ _ _

/-- The base map reconstructed after restriction is the restriction of
the original lift. Normality of the open subgroup is unnecessary. -/
theorem base_levelIso :
    q.base (levelIso φ H) = fixedFieldEquiv φ (p.lift φ) (p.apply φ) H.toSubgroup := by
  rw [← p.conjugation_level]
  exact q.base_conjugation _ _ _

end Nyll.NeukirchUchida.Pointed
