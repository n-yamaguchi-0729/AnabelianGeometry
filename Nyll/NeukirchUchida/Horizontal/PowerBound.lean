/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.CurvePowers
public import Nyll.NeukirchUchida.Transcendental
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants

/-!
# Uniform bound on nonconstant powers

Each curve bound controls functions transcendental over the coefficient
field. For the remaining functions, project onto the relative algebraic
closure of the coefficient field and induct on transcendence degree.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

universe u

variable {K : Type u} [Field K] [CharZero K]

private theorem finite_coordinates (C : Type*) [Field C] [CharZero C] [Algebra C K]
    (s : Set K) (hs : s.Finite) :
    ∃ t : Set C, t.Finite ∧ ∀ y : K, y ≠ 0 → ∃ f : K →ₗ[C] C,
      f y ≠ 0 ∧ ∀ x ∈ Submodule.span ℚ s, f x ∈ Submodule.span ℚ t := by
  let b := Module.Basis.ofVectorSpace C K
  let t := ⋃ x ∈ s, Set.range (b.repr x)
  refine ⟨t, hs.biUnion fun x _ ↦ (b.repr x).finite_range, fun y hy ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, b.repr y i ≠ 0 := by
    by_contra! h
    exact hy (b.repr.injective (by rw [map_zero]; exact Finsupp.ext h))
  refine ⟨b.coord i, hi, ?_⟩
  have hl : Submodule.span ℚ s ≤
      (Submodule.span ℚ t).comap ((b.coord i).restrictScalars ℚ) :=
    Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span
      (Set.mem_biUnion hx (Set.mem_range_self i))
  exact fun _ hx ↦ hl hx

variable [Algebra.EssFiniteType ℚ K]

private theorem power_bound_aux (m : ℕ) (hK : Algebra.trdeg ℚ K = m) :
    ∀ s : Set K, s.Finite → ∃ N : ℕ, ∀ (x y z : K) (n : ℕ),
      x ∈ Submodule.span ℚ s → y ∈ Submodule.span ℚ s → y ≠ 0 →
        x = z ^ n * y → Transcendental ℚ z → n ≤ N := by
  induction m generalizing K with
  | zero =>
    intro s _
    have := trdeg_eq_zero_iff.mp (hK.trans Nat.cast_zero)
    exact ⟨0, fun _ _ z _ _ _ _ _ hz ↦ (hz (Algebra.IsAlgebraic.isAlgebraic z)).elim⟩
  | succ m ih =>
    intro s hs
    have hne : Algebra.trdeg ℚ K ≠ 0 := by simp only [hK, Nat.cast_add, Nat.cast_one, ne_eq,
      add_eq_zero, Nat.cast_eq_zero, one_ne_zero, and_false, not_false_eq_true]
    obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.mp hne).transcendental
    obtain ⟨k, hk, hdeg, alg, htower, hfin, _⟩ := exists_curve_parameter hu
    obtain ⟨a, ha⟩ := curve_power_bound (Submodule.span k s) (Submodule.fg_span hs)
    let C := algebraicClosure k K
    have := Algebra.EssFiniteType.of_comp ℚ k K
    have : FiniteDimensional k C := FieldTheory.finite_algebraic_subextension k C K
    have := Algebra.EssFiniteType.comp ℚ k C
    have hC : Algebra.trdeg ℚ C = m := by
      rw [← trdeg_add_eq ℚ k, trdeg_eq_zero (R := k), add_zero,
        ← Cardinal.add_one_inj, hdeg, hK, Nat.cast_succ]
    obtain ⟨t, ht, hf⟩ := finite_coordinates C s hs
    obtain ⟨b, hb⟩ := ih hC t ht
    refine ⟨max a b, fun x y z n hx hy hy₀ h hz ↦ ?_⟩
    by_cases hc : IsAlgebraic k z
    · let c : C := ⟨z, mem_algebraicClosure_iff.mpr hc⟩
      have hcz : Transcendental ℚ c :=
        (transcendental_algebraMap_iff (algebraMap C K).injective).mp hz
      obtain ⟨f, hfy, hft⟩ := hf y hy₀
      refine le_max_of_le_right (hb _ _ _ n (hft x hx) (hft y hy) hfy ?_ hcz)
      have he : x = (c ^ n) • y := by rw [Algebra.smul_def, map_pow]; exact h
      rw [he, map_smul, smul_eq_mul]
    · have hl := Submodule.span_le_restrictScalars ℚ k s
      exact le_max_of_le_left (ha x y z n (hl hx) (hl hy) hy₀ h hc)

/-- In a finitely generated extension of the rationals, an unbounded
exponent in quotients of a fixed finite dimensional space is possible
only for algebraic constants. -/
theorem quotient_power_bound (S : Submodule ℚ K) (hs : S.FG) :
    ∃ N : ℕ, ∀ (x y z : K) (n : ℕ), x ∈ S → y ∈ S → y ≠ 0 →
      x = z ^ n * y → Transcendental ℚ z → n ≤ N := by
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ K)
  exact power_bound_aux m hm _ s.finite_toSet

end Nyll.NeukirchUchida.Horizontal
