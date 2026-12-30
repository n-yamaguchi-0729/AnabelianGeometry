/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.IndependentValues
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Bounded denominators in a full-rank value group

At maximal value rank a transcendence basis of independent values determines
all values up to a bounded denominator. One can therefore test the units of
any coarsening on a finitely generated free abelian group.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField

variable {K : Type*} [Field K] [CharZero K] {d : ℕ} {x : Fin d → Kˣ}
    {V : ValuationSubring K} [CharZero (ResidueField V)]

open MvPolynomial in
/-- At independent values every polynomial value is the value of a monomial. -/
theorem monomial_value (h : ValueIndependent V x)
    {p : MvPolynomial (Fin d) ℚ} (hp : p ≠ 0) :
    ∃ e : Fin d → ℕ, V.valuation (aeval (fun i ↦ (x i : K)) p) =
      V.valuation (↑(∏ i, x i ^ e i) : K) := by
  classical
  have := isTrivialOn_rat V
  let f := fun i ↦ (x i : K)
  let t (m : Fin d →₀ ℕ) := aeval f (monomial m (p.coeff m))
  let b (m : Fin d →₀ ℕ) := ∏ i, x i ^ m i
  have ht (m) (hm : m ∈ p.support) : V.valuation (t m) = V.valuation (b m) := by
    unfold t b
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul,
      Valuation.IsTrivialOn.eq_one _ (mem_support_iff.mp hm), one_mul]
    simp only [map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val, f]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun m ↦ V.valuation (t m))
    (support_nonempty.mpr hp)
  refine ⟨m, ?_⟩
  rw [p.as_sum, map_sum]
  apply Eq.trans _ (ht m hm)
  apply V.valuation.map_sum_eq_of_lt hm
  intro k hk
  obtain ⟨hk, hne⟩ := Finset.mem_sdiff.mp hk
  apply lt_of_le_of_ne (hmax _ hk)
  intro he
  change V.valuation (t k) = V.valuation (t m) at he
  rw [ht _ hk, ht _ hm] at he
  have hu : (∏ i, x i ^ ((k i : ℤ) - m i)) ∈ V.unitGroup := by
    simp only [zpow_sub, zpow_natCast, ← div_eq_mul_inv, Finset.prod_div_distrib]
    rw [V.mem_unitGroup_iff, Units.val_div_eq_div_val, map_div₀]
    exact (div_eq_one_iff_eq (V.valuation.ne_zero_iff.mpr (b m).ne_zero)).mpr he
  exact hne (Finset.mem_singleton.mpr
    (Finsupp.ext fun i ↦ Int.ofNat_inj.mp (sub_eq_zero.mp (h _ hu i))))

private theorem value_adjoin (h : ValueIndependent V x) {z : K} (hz : z ≠ 0)
    (hz' : z ∈ adjoin ℚ (Set.range fun i ↦ (x i : K))) :
    ∃ e : Fin d → ℤ, V.valuation z = V.valuation (↑(∏ i, x i ^ e i) : K) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff ℚ _ _).mp hz'
  have hp : p ≠ 0 := fun h ↦ hz (by rw [h, map_zero, zero_div])
  have hq : q ≠ 0 := fun h ↦ hz (by rw [h, map_zero, div_zero])
  obtain ⟨m, hm⟩ := monomial_value h hp
  obtain ⟨n, hn⟩ := monomial_value h hq
  refine ⟨fun i ↦ (m i : ℤ) - n i, ?_⟩
  simp only [zpow_sub, zpow_natCast, ← div_eq_mul_inv, Finset.prod_div_distrib]
  rw [Units.val_div_eq_div_val, map_div₀, map_div₀, hm, hn]

/-- A single positive exponent expresses every value as a product of the
given independent values. -/
theorem ValueIndependent.bounded [Algebra.EssFiniteType ℚ K]
    (h : ValueIndependent V x) (hd : Algebra.trdeg ℚ K ≤ d) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : Kˣ, ∃ e : Fin d → ℤ, a ^ N / (∏ i, x i ^ e i) ∈ V.unitGroup := by
  have := isTrivialOn_rat V
  let E := adjoin ℚ (Set.range fun i ↦ (x i : K))
  have hb := (h.algebraicIndependent ℚ).isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (by simpa using hd)
  have : Algebra.IsAlgebraic E K := hb.isAlgebraic_field
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp ℚ E K
  have : FiniteDimensional E K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨(Module.finrank E K).factorial, Nat.factorial_pos _, fun a ↦ ?_⟩
  obtain ⟨n, r, hn, hle, hr⟩ :=
    V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := E) (a : K))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn (hle.trans (minpoly.natDegree_le _))
  have hr₀ : (r : K) ≠ 0 := by
    apply V.valuation.ne_zero_iff.mp
    exact hr.symm.trans_ne (pow_ne_zero _ (V.valuation.ne_zero_iff.mpr a.ne_zero))
  obtain ⟨e, he⟩ := value_adjoin h hr₀ r.property
  let b := ∏ i, x i ^ e i
  refine ⟨fun i ↦ e i * k, ?_⟩
  have hprod : (∏ i, x i ^ (e i * k)) = b ^ k := by
    simp only [b, zpow_mul, zpow_natCast, Finset.prod_pow]
  rw [hprod, V.mem_unitGroup_iff, Units.val_div_eq_div_val, map_div₀]
  apply (div_eq_one_iff_eq (V.valuation.ne_zero_iff.mpr (b ^ k).ne_zero)).mpr
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow, hk, pow_mul, hr]
  exact congrArg (· ^ k) he

end Nyll.NeukirchUchida.Horizontal
