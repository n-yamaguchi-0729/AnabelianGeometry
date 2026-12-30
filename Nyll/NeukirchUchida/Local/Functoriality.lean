/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Correspondence

/-! # Functoriality and continuity of local reconstruction -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField

variable {K L M : Type*} [Field K] [Field L] [Field M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L
local notation "V" => SeparableClosure M

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}
    {ψ : Gal(SeparableClosure L/L) ≃ₜ* Gal(SeparableClosure M/M)}

namespace PreservesUpper

variable (h : PreservesUpper φ) (k : PreservesUpper ψ)

/-- Any isomorphism inducing the given homomorphism agrees with the reconstructed lift. -/
theorem lift_eq {e : T ≃+* S} (he : ∀ (g : Gal(S/K)) (x : T), φ g x = e.symm (g (e x))) :
    h.lift = e := realization_unique φ h.apply he

/-- The recovered lift determines the map on the local fields. -/
theorem base_eq {τ : L ≃+* K} (he : ∀ x : L, h.lift (algebraMap L T x) =
    algebraMap K S (τ x)) : h.base = τ := by
  ext x
  apply (algebraMap K S).injective
  rw [← h.lift_algebraMap, he]

/-- The recovered map is automatically continuous. -/
theorem continuous_base : Continuous h.base := continuous_equiv _

/-- The recovered map preserves the normalized discrete valuation. -/
theorem valuation_base (x : L) : localIntegerValuation K (h.base x) =
    localIntegerValuation L x := valuation_equiv h.base x

/-- The identity preserves every step of the filtration. -/
theorem refl (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    PreservesUpper (ContinuousMulEquiv.refl Gal(SeparableClosure K/K)) :=
  fun _ _ ↦ Iff.rfl

/-- Reconstruction preserves the identity on the separable closure. -/
theorem lift_refl : (refl K).lift = RingEquiv.refl S :=
  (refl K).lift_eq fun _ _ ↦ rfl

/-- Reconstruction preserves the identity on the ground field. -/
theorem base_refl : (refl K).base = RingEquiv.refl K := by
  apply (refl K).base_eq
  rw [lift_refl]
  exact fun _ ↦ rfl

/-- Reconstruction commutes with inversion on the separable closures. -/
theorem lift_symm : h.symm.lift = h.lift.symm := by
  apply h.symm.lift_eq
  intro g x
  have he := h.apply (φ.symm g) (h.lift.symm x)
  rw [φ.apply_symm_apply, h.lift.apply_symm_apply] at he
  exact ((h.lift.eq_symm_apply).mp he).symm

/-- Reconstruction commutes with inversion on the local fields. -/
theorem base_symm : h.symm.base = h.base.symm := by
  apply h.symm.base_eq
  rw [h.lift_symm]
  exact symm_over h.base h.lift h.lift_algebraMap

/-- The composite preserves the full upper filtration. -/
theorem trans (h : PreservesUpper φ) (k : PreservesUpper ψ) : PreservesUpper (φ.trans ψ) :=
  fun t g ↦ (h t g).trans (k t (φ g))

/-- Reconstruction reverses composition on the separable closures. -/
theorem lift_trans : (h.trans k).lift = k.lift.trans h.lift := by
  apply (h.trans k).lift_eq
  intro g x
  change ψ (φ g) x = k.lift.symm (h.lift.symm (g (h.lift (k.lift x))))
  rw [k.apply, h.apply]

/-- Reconstruction reverses composition on the local fields. -/
theorem base_trans : (h.trans k).base = k.base.trans h.base := by
  apply (h.trans k).base_eq
  intro x
  rw [h.lift_trans k, RingEquiv.trans_apply, k.lift_algebraMap,
    h.lift_algebraMap, RingEquiv.trans_apply]

end PreservesUpper

end Nyll.NeukirchUchida.Local
