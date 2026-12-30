/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.AbsoluteMap

/-! # Isomorphisms of absolute Galois groups with a specified conjugator -/

public section

namespace Nyll.NeukirchUchida.Pointed

open Field

variable {K L : Type*} [Field K] [Field L]

local notation "A" => AlgebraicClosure K
local notation "B" => AlgebraicClosure L

variable (h : Pointed K L (AlgebraicClosure K) (AlgebraicClosure L))

include h

/-- A specified element conjugating two group isomorphisms describes
the difference of their reconstructed lifts. -/
theorem lift_of_conjugate (φ ψ : Gal(A/K) ≃ₜ* Gal(B/L))
    (a : Gal(B/L)) (ha : ∀ g, a * φ g = ψ g * a) :
    h.lift φ = a.toRingEquiv.trans (h.lift ψ) := by
  apply (h φ).unique (h φ).exists.choose_spec
  refine ⟨⟨h.base ψ, fun x ↦ ?_⟩, fun g x ↦ ?_⟩
  · change h.lift ψ (a _) = _
    rw [a.commutes, h.lift_algebraMap]
  · apply a.injective
    change (a * φ g) x = a (a.symm ((h.lift ψ).symm (g (h.lift ψ (a x)))))
    rw [ha, a.apply_symm_apply]
    exact h.apply ψ g (a x)

/-- The element implementing an inner conjugacy is determined uniquely. -/
theorem conjugator_unique (φ ψ : Gal(A/K) ≃ₜ* Gal(B/L))
    {a b : Gal(B/L)} (ha : ∀ g, a * φ g = ψ g * a) (hb : ∀ g, b * φ g = ψ g * b) :
    a = b := by
  have he := (h.lift_of_conjugate φ ψ a ha).symm.trans (h.lift_of_conjugate φ ψ b hb)
  apply AlgEquiv.ext
  intro x
  exact (h.lift ψ).injective (DFunLike.congr_fun he x)

/-- For a nonempty isomorphism space the target has trivial centre. -/
theorem center_eq_bot_of_pointed (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    Subgroup.center Gal(B/L) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  exact h.conjugator_unique φ φ (a := a) (b := 1)
    (fun g ↦ (Subgroup.mem_center_iff.mp ha (φ g)).symm)
    (fun g ↦ by rw [one_mul, mul_one])

/-- A continuous isomorphism recovers both a field isomorphism and the
unique correction to the chosen absolute Galois group map. -/
theorem existsUnique_field_conjugator
    (φ : absoluteGaloisGroup K ≃ₜ* absoluteGaloisGroup L) :
    ∃! c : (L ≃+* K) × absoluteGaloisGroup L,
      ∀ g, c.2 * φ g = absoluteGaloisGroup.map c.1.toRingHom g * c.2 := by
  obtain ⟨τ, ⟨a, ha⟩, hu⟩ := h.existsUnique_absoluteMap φ
  refine ⟨(τ, a), ha, ?_⟩
  rintro ⟨σ, b⟩ hb
  change ∀ g, b * φ g = absoluteGaloisGroup.map σ.toRingHom g * b at hb
  obtain rfl := hu σ ⟨b, hb⟩
  exact Prod.ext rfl (h.conjugator_unique φ (absoluteMapEquiv σ) hb ha)

end Nyll.NeukirchUchida.Pointed
