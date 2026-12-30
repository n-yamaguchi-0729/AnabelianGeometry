/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RankCriterion
public import Nyll.NeukirchUchida.Horizontal.UnramifiedClasses
public import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-!
# Divisorial support and finite multiplicative rank

Suppose a family of discrete valuations detects every nonconstant
function. Functions supported on a finite subset have finite multiplicative
rank modulo constants, by taking orders at the exceptional valuations.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Horizontal

open KummerMap WithZero

private theorem lift_image {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [IsNoetherian ℤ N] (f : M →ₗ[ℤ] N) (S : Submodule ℤ M) :
    ∃ T : Submodule ℤ M, T.FG ∧ T ≤ S ∧ S.map f ≤ T.map f := by
  obtain ⟨s, hs⟩ := isNoetherian_def.mp (inferInstance : IsNoetherian ℤ N) (S.map f)
  choose u hu hfu using fun y : s ↦ (show y.val ∈ S.map f by
    rw [← hs]; exact Submodule.subset_span y.property)
  refine ⟨Submodule.span ℤ (Set.range u), Submodule.fg_span (Set.finite_range _),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hu), ?_⟩
  rw [← hs]
  refine Submodule.span_le.mpr fun y hy ↦ ?_
  exact ⟨u ⟨y, hy⟩, Submodule.subset_span (Set.mem_range_self _), hfu ⟨y, hy⟩⟩

variable {K : Type*} [Field K]

/-- Additive orders of a function at a collection of discrete valuations.
Our sign is that of the logarithm of the multiplicative valuation. -/
def orders (s : Set (Valuation K ℤᵐ⁰)) : Additive Kˣ →ₗ[ℤ] (s → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun a v := log (v.val a.toMul)
      map_zero' := funext fun v ↦ by
        change log (v.val 1) = 0
        rw [map_one, log_one]
      map_add' a b := funext fun v ↦ by
        change log (v.val ((a.toMul : K) * (b.toMul : K))) = _
        rw [map_mul, log_mul (v.val.ne_zero_iff.mpr a.toMul.ne_zero)
          (v.val.ne_zero_iff.mpr b.toMul.ne_zero)]
        rfl }

theorem orders_eq_zero {s : Set (Valuation K ℤᵐ⁰)} {a : Additive Kˣ} :
    orders s a = 0 ↔ ∀ v ∈ s, v a.toMul = 1 := by
  constructor
  · intro h v hv
    have he : log (v a.toMul) = 0 := congrFun h ⟨v, hv⟩
    rw [← exp_log (v.ne_zero_iff.mpr a.toMul.ne_zero), he, exp_zero]
  intro h
  exact funext fun v ↦ show log (v.val a.toMul) = 0 by rw [h _ v.property, log_one]

variable [CharZero K] {p : ∀ n : ℕ, n ≠ 0 → Classes n K}

/-- Functions supported on a fixed finite set of divisors lie in a
finitely generated multiplicative group up to constants. -/
theorem finiteRankReps_of_support {s t : Set (Valuation K ℤᵐ⁰)} (ht : t.Finite)
    (hsep : ∀ x : Kˣ, (∀ v ∈ s ∪ t, v x = 1) → IsAlgebraic ℚ (x : K))
    (he : ∀ n hn, ∃ y : Kˣ, p n hn = classOf n y ∧ orders s (Additive.ofMul y) = 0) :
    FiniteRankReps p := by
  have : Finite t := ht
  obtain ⟨T, hT, hle, hmap⟩ := lift_image (orders t) (orders s).ker
  refine ⟨T, hT, fun n hn ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := he n hn
  let a := Additive.ofMul y
  have ha : a ∈ (orders s).ker := he
  obtain ⟨b, hb, hba⟩ := hmap (show orders t a ∈ _ from ⟨a, ha, rfl⟩)
  have hs : orders s (a - b) = 0 := (orders s).ker.sub_mem ha (hle hb)
  have ht : orders t (a - b) = 0 := by rw [map_sub, hba, sub_self]
  have hconst := hsep (a - b).toMul (fun v hv ↦ hv.elim (orders_eq_zero.mp hs v)
    (orders_eq_zero.mp ht v))
  let c : algebraicClosure ℚ K := ⟨(a - b).toMul, mem_algebraicClosure_iff.mpr hconst⟩
  let u := Units.mk0 c (fun h ↦ (a - b).toMul.ne_zero (congrArg Subtype.val h))
  refine ⟨⟨b, hb⟩, u, ?_⟩
  have hu : Units.map (algebraMap (algebraicClosure ℚ K) K).toMonoidHom u =
      (a - b).toMul := Units.ext rfl
  rw [hu, toMul_sub]
  change p n hn = classOf n ((y / b.toMul) * b.toMul)
  rw [div_mul_cancel, hy]

/-- It suffices to know the divisorial support modulo the exponent,
provided the complementary divisor class group has no divisible torsion. -/
theorem finiteRankReps_of_unramified {s t : Set (Valuation K ℤᵐ⁰)} (ht : t.Finite)
    (hsep : ∀ x : Kˣ, (∀ v ∈ s ∪ t, v x = 1) → IsAlgebraic ℚ (x : K))
    (hc : NoDivisibleTorsion ((s → ℤ) ⧸ (orders s).range))
    (hp : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (he : ∀ n hn, ∃ y : Kˣ, p n hn = classOf n y ∧
      ∀ v ∈ s, (n : ℤ) ∣ log (v y)) : FiniteRankReps p := by
  apply finiteRankReps_of_support ht hsep
  apply representatives_of_unramified _ hc hp
  intro n hn
  obtain ⟨y, hy, hv⟩ := he n hn
  choose a ha using fun v : s ↦ hv v.val v.property
  refine ⟨y, a, hy, funext fun v ↦ ?_⟩
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact ha v

end Nyll.NeukirchUchida.Horizontal
