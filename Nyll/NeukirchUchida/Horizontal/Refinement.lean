/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Refining a place by a place of its residue field

Pull back the second valuation ring along the first residue map. The resulting
valuation ring has residue field canonically identified with the final residue.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open ValuationSubring IsLocalRing

variable {K : Type*} [Field K]

/-- Compose two places. The composite has the prescribed ring of integral elements
and induces the same residue map as successive reduction. -/
theorem exists_refinement (V : ValuationSubring K) (W : ValuationSubring (ResidueField V)) :
    ∃ (U : ValuationSubring K) (_ : U ≤ V),
      (∀ a : V, (a : K) ∈ U ↔ residue V a ∈ W) ∧
      ∃ e : ResidueField U ≃+* ResidueField W, ∀ x : U, ∀ a : V, (x : K) = a →
        ∀ b : W, residue V a = b → e (residue U x) = residue W b := by
  let S := (W.toSubring.comap (residue V)).map V.subtype
  have hs (x : V) : (x : K) ∈ S ↔ residue V x ∈ W := by
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, h⟩
    exact (show y = x from Subtype.ext h) ▸ hy
  have hsmall {x : K} (hx : x ∈ V.nonunits) : x ∈ S := by
    let y : V := ⟨x, nonunits_subset hx⟩
    apply (hs y).mpr
    rw [(residue_eq_zero_iff y).mpr (coe_mem_nonunits_iff.mp hx)]
    exact W.zero_mem
  have hval (x : K) : x ∈ S ∨ x⁻¹ ∈ S := by
    by_cases hx : x ∈ V
    · by_cases hi : x⁻¹ ∈ V
      · by_cases h0 : x = 0
        · exact Or.inl (h0 ▸ S.zero_mem)
        let a : V := ⟨x, hx⟩
        let b : V := ⟨x⁻¹, hi⟩
        have hab : a * b = 1 := Subtype.ext (mul_inv_cancel₀ h0)
        have hinv : (residue V a)⁻¹ = residue V b :=
          inv_eq_of_mul_eq_one_right (by rw [← map_mul, hab, map_one])
        rw [← show (a : K) = x from rfl]
        exact (W.mem_or_inv_mem (residue V a)).imp (hs a).mpr
          (fun h ↦ (hs b).mpr (hinv ▸ h))
      exact Or.inl (hsmall ((V.mem_nonunits_iff_or).mpr (.inr hi)))
    exact Or.inr (hsmall ((V.inv_mem_nonunits_iff).mpr (.inr hx)))
  let U := ValuationSubring.ofSubring S hval
  have hle : U ≤ V := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  let f : U →+* W := ((residue V).comp (U.inclusion V hle)).codRestrict W
    (fun x ↦ (hs _).mp x.property)
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := residue_surjective (b : ResidueField V)
    exact ⟨⟨a, (hs a).mpr (ha.symm ▸ b.property)⟩, Subtype.ext ha⟩
  have := IsLocalHom.of_surjective f hf
  have hsurj : Function.Surjective (ResidueField.map f) := by
    intro y
    obtain ⟨b, rfl⟩ := residue_surjective y
    obtain ⟨x, rfl⟩ := hf b
    exact ⟨residue U x, rfl⟩
  refine ⟨U, hle, hs, RingEquiv.ofBijective _ ⟨(ResidueField.map f).injective, hsurj⟩,
    fun x a ha b hb ↦ ?_⟩
  have he : U.inclusion V hle x = a := Subtype.ext ha
  exact congrArg (residue W) (show f x = b from Subtype.ext ((congrArg (residue V) he).trans hb))

/-- A characteristic-zero residue field forces the place to be trivial on the rationals. -/
theorem isTrivialOn_rat [CharZero K] (V : ValuationSubring K) [CharZero (ResidueField V)] :
    V.valuation.IsTrivialOn ℚ := by
  refine .of_le_one _ fun x ↦ (V.valuation_le_one_iff _).mpr ?_
  have hunit : IsUnit (x.den : V) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr x.den_nz)
  obtain ⟨b, hb⟩ := hunit.exists_right_inv
  have hb' : (x.den : K) * (b : K) = 1 := by simpa using congrArg V.subtype hb
  change (x : K) ∈ V
  rw [Rat.cast_def, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hb']
  exact V.mul_mem _ _ (intCast_mem _ _) b.property

end Nyll.NeukirchUchida.Horizontal
