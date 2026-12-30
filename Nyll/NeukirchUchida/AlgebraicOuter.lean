/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Pointed

/-! # Outer correspondence from pointed reconstruction over algebraic closures -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Pointed

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

variable (h : Pointed K L A B)

omit [IsAlgClosure K A] [IsAlgClosure L B] in
/-- The canonical base map is insensitive to inner conjugation. -/
theorem base_eq_of_outer {φ ψ : Gal(A/K) ≃ₜ* Gal(B/L)}
    (he : (outerSetoid _ _).r φ ψ) : h.base φ = h.base ψ := by
  obtain ⟨a, ha⟩ := he
  let e := a.toRingEquiv.trans (h.lift ψ)
  have hb (x : L) : e (algebraMap L B x) = algebraMap K A (h.base ψ x) := by
    change h.lift ψ (a _) = _
    rw [a.commutes, h.lift_algebraMap]
  have hc : φ = conjugation (h.base ψ) e hb := by
    ext g x
    apply a.injective
    change (a * φ g) x = a (a.symm ((h.lift ψ).symm (g (e x))))
    rw [ha, a.apply_symm_apply]
    exact h.apply ψ g (a x)
  rw [hc, h.base_conjugation]

/-- For algebraic closures a pointed reconstruction theorem induces
the outer correspondence on the actual base fields in any characteristic. -/
def algebraicOuterEquiv :
    (L ≃+* K) ≃ Quotient (outerSetoid Gal(A/K) Gal(B/L)) where
  toFun τ := Quotient.mk _ (conjugation τ (IsAlgClosure.equivOfEquiv B A τ)
    (IsAlgClosure.equivOfEquiv_algebraMap B A τ))
  invFun := Quotient.lift h.base (fun _ _ r ↦ h.base_eq_of_outer r)
  left_inv τ := h.base_conjugation τ _ _
  right_inv := by
    rintro ⟨φ⟩
    exact (lift_independent (h.base φ) _ (h.lift φ)
      (IsAlgClosure.equivOfEquiv_algebraMap B A _) (h.lift_algebraMap φ)).trans
      (congrArg (Quotient.mk _) (h.conjugation_lift φ))

/-- Evaluation of the inverse on a representative. -/
theorem algebraicOuterEquiv_symm_mk (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    h.algebraicOuterEquiv.symm (Quotient.mk _ φ) = h.base φ := rfl

end Nyll.NeukirchUchida.Pointed
