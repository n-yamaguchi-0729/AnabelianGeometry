/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.Ring

/-!
# Bounding powers on a curve

In a function field of a curve, quotients of members of one finite dimensional
space cannot be arbitrarily large powers of nonconstant functions. We use the
linear growth of spaces spanned by polynomials times a fixed rational basis.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Module Polynomial
open scoped nonZeroDivisors

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem pow_rank {z e : K} (hz : Transcendental k z) (he : e ≠ 0)
    (V : Submodule k K) [Module.Finite k V] {a : ℕ}
    (hm : ∀ i < a, e * z ^ i ∈ V) : a ≤ finrank k V := by
  have hli : LinearIndependent k (fun i : ℕ ↦ z ^ i) := by
    have h := (basisMonomials k).linearIndependent.map' (aeval z).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hz))
    simpa [Function.comp_def, coe_basisMonomials, ← C_mul_X_pow_eq_monomial] using h
  have h := (hli.comp (Fin.val : Fin a → ℕ) Fin.val_injective).map' (LinearMap.mulLeft k e)
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ he))
  rw [← Fintype.card_fin a, ← finrank_span_eq_card h]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    fun i ↦ hm i i.isLt))

private theorem iterate_mul {W : ℕ → Submodule k K} {x y z e : K} {C m n : ℕ}
    (h : x = z ^ n * y)
    (hx : ∀ j u, u ∈ W j → x * u ∈ W (j + C))
    (hy : ∀ j u, u ∈ W j → y * u ∈ W (j + C))
    (he : ∀ i < n, e * z ^ i ∈ W m) (l : ℕ) :
    ∀ i < (l + 1) * n, y ^ l * e * z ^ i ∈ W (m + l * C) := by
  induction l with
  | zero => simpa using he
  | succ l ih =>
    intro i hi
    rw [Nat.succ_mul] at hi
    rw [Nat.succ_mul, ← add_assoc, pow_succ', mul_assoc, mul_assoc]
    by_cases hi' : i < (l + 1) * n
    · rw [← mul_assoc (y ^ l)]
      exact hy _ _ (ih i hi')
    have hni : n ≤ i := le_trans (by rw [Nat.succ_mul]; omega) (le_of_not_gt hi')
    rw [show i = n + (i - n) by omega, pow_add,
      show y * (y ^ l * (e * (z ^ n * z ^ (i - n)))) =
        x * (y ^ l * e * z ^ (i - n)) by rw [h]; ring]
    exact hx _ _ (ih _ (by omega))

variable [Algebra (RatFunc k) K]
    {ι : Type*} (b : Basis ι (RatFunc k) K)

local notation "t" => algebraMap (RatFunc k) K RatFunc.X

private noncomputable def layers (m : ℕ) : Submodule k K :=
  Submodule.span k (Set.range (fun p : ι × Fin (m + 1) ↦ t ^ (p.2 : ℕ) * b p.1))

private theorem layer_mem (i : ι) {m j : ℕ} (h : j ≤ m) :
    t ^ j * b i ∈ layers b m :=
  Submodule.subset_span ⟨(i, ⟨j, Nat.lt_succ_of_le h⟩), rfl⟩

private theorem layer_mul {u : K} {m n : ℕ}
    (h : ∀ (i : ι) (j : ℕ), j ≤ m → u * (t ^ j * b i) ∈ layers b n) :
    ∀ x ∈ layers b m, u * x ∈ layers b n := by
  have hl : layers b m ≤ (layers b n).comap (LinearMap.mulLeft k u) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun p ↦ h p.1 p.2 (Nat.le_of_lt_succ p.2.isLt))
  exact fun _ hx ↦ hl hx

private theorem shift {u : K} {C : ℕ} (h : ∀ i, u * b i ∈ layers b C) :
    ∀ m x, x ∈ layers b m → u * x ∈ layers b (m + C) := by
  intro m
  apply layer_mul
  intro i j hj
  rw [mul_left_comm]
  refine layer_mul b ?_ _ (h i)
  intro a l hl
  rw [← mul_assoc, ← pow_add]
  exact layer_mem b a (add_le_add hj hl)

variable [IsScalarTower k (RatFunc k) K]

private theorem polynomial_mem (p : k[X]) (i : ι) {m : ℕ} (h : p.natDegree ≤ m) :
    (algebraMap k[X] (RatFunc k) p) • b i ∈ layers b m := by
  rw [Algebra.smul_def, p.as_sum_range_C_mul_X_pow, map_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, mul_assoc, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (layer_mem b i
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans h))

variable [Finite ι]

private theorem clear_layers {s : Set K} (hs : s.Finite) :
    ∃ (d : K) (m : ℕ), d ≠ 0 ∧ ∀ x ∈ s, d * x ∈ layers b m := by
  classical
  let := Fintype.ofFinite ι
  let := hs.fintype
  let f (p : s × ι) := b.repr p.1.val p.2
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite k[X]⁰ f
  choose P hP using show ∀ i, ∃ p, algebraMap k[X] (RatFunc k) p = D.val • f i from hD
  let d := algebraMap k[X] (RatFunc k) D.val
  have hd : d ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors (algebraMap k[X] (RatFunc k))
    (RatFunc.algebraMap_injective k) D.property
  refine ⟨algebraMap (RatFunc k) K d, Finset.univ.sup (fun i ↦ (P i).natDegree),
    (_root_.map_ne_zero _).mpr hd, fun x hx ↦ ?_⟩
  rw [← b.sum_repr x, Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hp := polynomial_mem b (P (⟨x, hx⟩, i)) i
    (Finset.le_sup (f := fun i ↦ (P i).natDegree) (Finset.mem_univ _))
  rw [hP, Algebra.smul_def D.val, mul_smul, Algebra.smul_def] at hp
  exact hp

private theorem clear_products (S : Submodule k K) (hs : S.FG) :
    ∃ (d : K) (C : ℕ), d ≠ 0 ∧ ∀ x ∈ S, ∀ m u, u ∈ layers b m →
      d * x * u ∈ layers b (m + C) := by
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨d, C, hd, hc⟩ := clear_layers b (s.finite_toSet.mul (Set.finite_range b))
  refine ⟨d, C, hd, fun x hx ↦ shift b fun i ↦ ?_⟩
  rw [mul_right_comm]
  have hl : Submodule.span k (s : Set K) ≤ (layers b C).comap (LinearMap.mulLeft k (d * b i)) := by
    refine Submodule.span_le.mpr fun y hy ↦ ?_
    change d * b i * y ∈ layers b C
    rw [mul_right_comm, mul_assoc]
    exact hc _ ⟨y, hy, b i, Set.mem_range_self _, rfl⟩
  exact hl hx

omit [IsScalarTower k (RatFunc k) K] [Finite ι] in
private theorem layers_rank [Fintype ι] (m : ℕ) :
    finrank k (layers b m) ≤ Fintype.card ι * (m + 1) := by
  unfold layers
  refine (finrank_range_le_card _).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Std.le_refl]

/-- For functions on a fixed curve in a fixed finite-dimensional space, a
quotient which is a nonconstant power has uniformly bounded exponent. -/
theorem curve_power_bound [FiniteDimensional (RatFunc k) K]
    (S : Submodule k K) (hs : S.FG) :
    ∃ N : ℕ, ∀ (x y z : K) (n : ℕ), x ∈ S → y ∈ S → y ≠ 0 →
      x = z ^ n * y → Transcendental k z → n ≤ N := by
  classical
  let b := Module.finBasis (RatFunc k) K
  obtain ⟨d, C, hd, hc⟩ := clear_products b S hs
  refine ⟨Fintype.card (Fin (finrank (RatFunc k) K)) * (C + 1), ?_⟩
  intro x y z n hx hy hy₀ h hz
  obtain ⟨e, m, he, hem⟩ := clear_layers b (Set.finite_range fun j : Fin n ↦ z ^ (j : ℕ))
  have h' : d * x = z ^ n * (d * y) := by rw [h, mul_left_comm]
  have hm := iterate_mul h' (hc _ hx) (hc _ hy)
    (m := m) (e := e) (fun j hj ↦ hem _ ⟨⟨j, hj⟩, rfl⟩) m
  have : Module.Finite k (layers b (m + m * C)) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
  refine (pow_rank hz (mul_ne_zero (pow_ne_zero m (mul_ne_zero hd hy₀)) he) _ hm).trans
    ((layers_rank b _).trans ?_)
  rw [← mul_assoc, mul_comm (m + 1), mul_assoc]
  exact Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.mul_add]; omega)

end Nyll.NeukirchUchida.Horizontal
