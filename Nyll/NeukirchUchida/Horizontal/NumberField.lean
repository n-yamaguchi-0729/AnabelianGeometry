/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Divisors
public import Nyll.NeukirchUchida.Horizontal.RefinedValues

/-!
# Specialization to a number field

Refine horizontal divisors recursively. The resulting places need not be
discrete when the transcendence degree is greater than one.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing ValuationSubring WithZero

universe u

variable {K : Type u} [Field K]

private theorem refine_integral {v : Valuation K ℤᵐ⁰} (hv : Function.Surjective v)
    {d : ℕ} (h : ∀ t : Set (ResidueField v.valuationSubring), t.Finite →
      ∃ W : ValuationSubring (ResidueField v.valuationSubring),
        NumberField (ResidueField W) ∧ (∃ x : Fin d → _, SquareIndependent W x) ∧ t ⊆ W)
    {s : Set K} (hs : s.Finite) (hV : s ⊆ v.valuationSubring) :
    ∃ U : ValuationSubring K, U ≤ v.valuationSubring ∧ NumberField (ResidueField U) ∧
      (∃ x : Fin (d + 1) → Kˣ, SquareIndependent U x) ∧ s ⊆ U := by
  let V := v.valuationSubring
  let t := ((↑) : V → K) ⁻¹' s
  have ht : t.Finite := hs.preimage Subtype.val_injective.injOn
  obtain ⟨W, hW, ⟨x, hx⟩, hw⟩ := h _ (ht.image (residue V))
  obtain ⟨U, hle, hu, e, _⟩ := exists_refinement V W
  refine ⟨U, hle, NumberField.of_ringEquiv _ _ e.symm,
    squareIndependent_refine hv W hle hu hx, fun y hy ↦ ?_⟩
  exact (hu ⟨y, hV hy⟩).mpr (hw ⟨⟨y, hV hy⟩, hy, rfl⟩)

variable [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- Specialization to a number field by a flag with the full rank modulo squares. -/
theorem exists_integral_flag {n : ℕ} (hK : Algebra.trdeg ℚ K = n) :
    ∀ s : Set K, s.Finite →
      ∃ V : ValuationSubring K, NumberField (ResidueField V) ∧
        (∃ x : Fin n → Kˣ, SquareIndependent V x) ∧ s ⊆ V := by
  induction n generalizing K with
  | zero =>
    intro s _
    have := numberField_of_trdeg_zero (K := K) (hK.trans Nat.cast_zero)
    let V : ValuationSubring K := ⊤
    let e : K ≃+* V := Subring.topEquiv.symm
    let f := (residue V).comp e.toRingHom
    have hf : Function.Surjective f := residue_surjective.comp e.surjective
    exact ⟨V, NumberField.of_ringEquiv _ _ (RingEquiv.ofBijective f ⟨f.injective, hf⟩),
      ⟨Fin.elim0, fun _ _ _ i ↦ i.elim0⟩, fun x _ ↦ ValuationSubring.mem_top x⟩
  | succ n ih =>
    intro s hs
    have hne : Algebra.trdeg ℚ K ≠ 0 := by simp only [hK, Nat.cast_add, Nat.cast_one, ne_eq,
      add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false, not_false_eq_true]
    obtain ⟨v, hv, _, hgood⟩ := exists_divisor_avoiding hne (hs.sdiff (t := {0}))
      (by simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false,
        not_false_eq_true]) Set.finite_empty
    obtain ⟨hsurj, _, hchar, hfg, hdeg⟩ := hv
    have hd : Algebra.trdeg ℚ (ResidueField v.valuationSubring) = n := by
      rw [← Cardinal.add_one_inj, hdeg, hK, Nat.cast_succ]
    have hv' : s ⊆ v.valuationSubring := by
      intro x hx
      by_cases h0 : x = 0
      · exact h0 ▸ v.valuationSubring.zero_mem
      exact (v.mem_valuationSubring_iff x).mpr (hgood x ⟨hx, h0⟩).le
    obtain ⟨U, _, hu⟩ := refine_integral hsurj (ih hd) hs hv'
    exact ⟨U, hu⟩

/-- Every finite collection is integral at a place with number field residue. -/
theorem exists_integral_numberField (s : Set K) (hs : s.Finite) :
    ∃ V : ValuationSubring K, NumberField (ResidueField V) ∧ s ⊆ V := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ K)
  obtain ⟨U, hU, _, hu⟩ := exists_integral_flag hn s hs
  exact ⟨U, hU, hu⟩

/-- For almost every rational value of a chosen parameter there is a place
specializing it to that value, with number field residue and preserving
all prescribed nonzero elements as units. -/
theorem eventually_numberField_flags {n : ℕ} (hK : Algebra.trdeg ℚ K = ↑(n + 1))
    {t : K} (ht : Transcendental ℚ t)
    {s : Set K} (hs : s.Finite) (h0 : 0 ∉ s) :
    ∀ᶠ c : ℚ in cofinite, ∃ V : ValuationSubring K, NumberField (ResidueField V) ∧
      (∃ x : Fin (n + 1) → Kˣ, SquareIndependent V x) ∧
      (∃ v : Valuation K ℤᵐ⁰, Function.Surjective v ∧ V ≤ v.valuationSubring) ∧
      t - algebraMap ℚ K c ∈ V.nonunits ∧
      ∀ x ∈ s, V.valuation x = 1 := by
  obtain ⟨v, _, hv, hu⟩ := exists_divisors_above ht
  have hgood : ∀ᶠ c in cofinite, ∀ x ∈ s, v c x = 1 :=
    (eventually_all_finite hs).mpr fun x hx ↦ hu x (fun h ↦ h0 (h ▸ hx))
  filter_upwards [hgood] with c hc
  obtain ⟨⟨hsurj, _, hchar, hfg, hdeg⟩, htc⟩ := hv c
  let V := (v c).valuationSubring
  have hd : Algebra.trdeg ℚ (ResidueField V) = n := by
    rw [← Cardinal.add_one_inj, hdeg, hK, Nat.cast_succ]
  have hV : s ∪ (fun x : K ↦ x⁻¹) '' s ⊆ V := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact ((v c).mem_valuationSubring_iff x).mpr (hc x hx).le
    · exact ((v c).mem_valuationSubring_iff _).mpr (by rw [map_inv₀, hc y hy, inv_one])
  obtain ⟨U, hle, hn, hx, hU⟩ := refine_integral hsurj (exists_integral_flag hd)
    (hs.union (hs.image _)) hV
  refine ⟨U, hn, hx, ⟨_, hsurj, hle⟩, (nonunits_le_nonunits.mpr hle) ?_, fun x hx ↦ ?_⟩
  · let a : V := ⟨_, ((v c).mem_valuationSubring_iff _).mpr htc.le⟩
    exact (coe_mem_nonunits_iff (a := a)).mpr ((Valuation.mem_maximalIdeal_iff K _).mpr htc)
  · exact le_antisymm ((U.valuation_le_one_iff _).mpr (hU (.inl hx)))
      ((U.valuation.one_le_val_iff (fun h ↦ h0 (h ▸ hx))).mpr
        ((U.valuation_le_one_iff _).mpr (hU (.inr ⟨x, hx, rfl⟩))))

/-- Specialization preserving any finite set of nonzero functions as units. -/
theorem eventually_numberField_places {t : K} (ht : Transcendental ℚ t)
    {s : Set K} (hs : s.Finite) (h0 : 0 ∉ s) :
    ∀ᶠ c : ℚ in cofinite, ∃ V : ValuationSubring K, NumberField (ResidueField V) ∧
      V.valuation.IsTrivialOn ℚ ∧ t - algebraMap ℚ K c ∈ V.nonunits ∧
      ∀ x ∈ s, V.valuation x = 1 := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ K)
  cases n with
  | zero => exact ((trdeg_ne_zero_iff.mpr ⟨t, ht⟩) (hn.trans Nat.cast_zero)).elim
  | succ n =>
    filter_upwards [eventually_numberField_flags hn ht hs h0] with c hc
    obtain ⟨V, hV, _, _, hc⟩ := hc
    exact ⟨V, hV, isTrivialOn_rat V, hc⟩

end Nyll.NeukirchUchida.Horizontal
