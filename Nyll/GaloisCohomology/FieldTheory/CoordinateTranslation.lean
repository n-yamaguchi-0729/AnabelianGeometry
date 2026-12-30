/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Translating one coordinate in an algebraic closure -/

public section

namespace GaloisCohomology

open IntermediateField

variable {F X : Type*} [Field F] [Field X] [Algebra F X] [IsAlgClosed X] {t : X}

/-- If an algebraically closed field is algebraic over a rational
function field, any translation of the variable extends to an
automorphism over the coefficients. -/
theorem exists_coordinate_translation (ht : Transcendental F t)
    (ha : Algebra.IsAlgebraic F⟮t⟯ X) (c : F) :
    ∃ g : X ≃ₐ[F] X, g t = t + algebraMap F X c := by
  let u := t + algebraMap F X c
  have hu : Transcendental F u := by
    intro h
    exact ht (by simpa only [u, add_sub_cancel_right] using h.sub (isAlgebraic_algebraMap c))
  have ha' : Algebra.IsAlgebraic F⟮u⟯ X := by
    unfold u
    rwa [adjoin_simple_add_algebraMap]
  have h₁ : IsAlgClosure F⟮t⟯ X := ⟨inferInstance, ha⟩
  have h₂ : IsAlgClosure F⟮u⟯ X := ⟨inferInstance, ha'⟩
  let e : F⟮t⟯ ≃ₐ[F] F⟮u⟯ := (RatFunc.algEquivOfTranscendental t ht).symm.trans
    (RatFunc.algEquivOfTranscendental u hu)
  let r : X ≃+* X := IsAlgClosure.equivOfEquiv X X e.toRingEquiv
  have he (a : F⟮t⟯) : r (a : X) = (e a : X) :=
    IsAlgClosure.equivOfEquiv_algebraMap X X e.toRingEquiv a
  let g : X ≃ₐ[F] X :=
    AlgEquiv.ofCommutes r fun b ↦ (he (algebraMap F F⟮t⟯ b)).trans
      (congrArg Subtype.val (e.commutes b))
  refine ⟨g, (he (AdjoinSimple.gen F t)).trans ?_⟩
  unfold e
  rw [AlgEquiv.trans_apply, RatFunc.algEquivOfTranscendental_symm_gen]
  exact RatFunc.algEquivOfTranscendental_X u hu

end GaloisCohomology
