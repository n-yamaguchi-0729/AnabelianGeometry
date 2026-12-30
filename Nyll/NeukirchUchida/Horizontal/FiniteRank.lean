/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.IntegerTests
public import Nyll.NeukirchUchida.Horizontal.UnitTests

/-!
# Recovering a geometric representative from finite multiplicative rank

Unlike a bound on linear span, finite multiplicative rank allows arbitrary
integer powers of each generator. The order at two of specialized norms
detects every nonconstant direction in this lattice.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Module Filter IsLocalRing KummerMap

variable {D K : Type*} [Field D] [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    {q : ∀ n : ℕ, n ≠ 0 → Dˣ →* Classes n K} {x : Dˣ}
    {M : Submodule ℤ (Additive Kˣ)}

local notation "C" => algebraicClosure ℚ K
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap C K))

private theorem detects (y : M)
    (h : ∀ᶠ k : ℕ in atTop, ∃ T : UnitTest q x M, residue T.P.W (T.b y) = 2 ^ k) :
    ∃ (f : M →ₗ[ℤ] ℤ) (w : ℤ), f y ≠ 0 ∧
      ∀ n hn (a : M) (c : Cˣ), q n hn x = classOf n (ι c * a.val.toMul) →
        (n : ℤ) ∣ w - f a := by
  have : NumberField C :=
    { to_finiteDimensional := FieldTheory.finite_algebraic_subextension ℚ C K }
  obtain ⟨k, T, hT⟩ := h.exists
  obtain ⟨l, hkl, S, hS⟩ := ((eventually_gt_atTop k).and h).exists
  let d : ℤ := finrank ℚ C
  refine ⟨d • (S.degree • T.order - T.degree • S.order),
    d * (S.degree * T.value - T.degree * S.value), ?_,
    fun n hn a c he ↦ T.compare S a c n hn he⟩
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, T.order_two_pow y k hT,
    S.order_two_pow y l hS]
  rw [show S.degree * (T.degree * (k : ℤ)) - T.degree * (S.degree * (l : ℤ)) =
    S.degree * T.degree * ((k : ℤ) - l) by ring]
  exact mul_ne_zero (Int.natCast_ne_zero.mpr finrank_pos.ne')
    (mul_ne_zero (mul_ne_zero S.degree_ne_zero T.degree_ne_zero)
      (sub_ne_zero.mpr (Int.ofNat_lt.mpr hkl).ne))

/-- For coherent Kummer classes one may allow arbitrary exponents on a
fixed finite list of functions and arbitrary algebraic constants, provided
there are compatible specializations at sufficiently many powers of two. -/
theorem exists_rep_of_finiteRank (hM : M.FG)
    (hq : ∀ m n hm hn (d : m ∣ n), reduce d (q n hn x) = q m hm x)
    (he : ∀ n hn, ∃ (y : M) (c : Cˣ), q n hn x = classOf n (ι c * y.val.toMul))
    (ht : ∀ y : M, Transcendental ℚ (y.val.toMul : K) →
      ∀ᶠ k : ℕ in atTop, ∃ T : UnitTest q x M, residue T.P.W (T.b y) = 2 ^ k) :
    ∃ y : Kˣ, ∀ n hn, ∃ c : Cˣ, q n hn x = classOf n (ι c * y) := by
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hM
  let r (n : ℕ) (a : M) := ∃ c : Cˣ, ∀ hn, q n hn x = classOf n (ι c * a.val.toMul)
  suffices ∃ a, ∀ n, n ≠ 0 → r n a by
    obtain ⟨a, ha⟩ := this
    refine ⟨a.val.toMul, fun n hn ↦ ?_⟩
    obtain ⟨c, hc⟩ := ha n hn
    exact ⟨c, hc hn⟩
  refine exists_rep_of_integer_tests r ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨a, c, hc⟩ := he n hn
    exact ⟨a, c, fun _ ↦ hc⟩
  · rintro m n hm hn d a ⟨c, hc⟩
    refine ⟨c, fun _ ↦ ?_⟩
    rw [← hq _ _ hm hn d, hc hn, reduce_classOf]
  · rintro n hn a b ⟨c, hc⟩
    refine ⟨c, fun _ ↦ ?_⟩
    have hb : classOf n (b.val.toMul ^ n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨b.val.toMul, rfl⟩
    change _ = classOf n (ι c * (a.val.toMul * ((n : ℤ) • b.val).toMul))
    rw [toMul_zsmul, zpow_natCast, ← mul_assoc,
      map_mul (classOf n) _ (b.val.toMul ^ n), hb, hc hn]
    exact (mul_one (classOf n (ι c * a.val.toMul))).symm
  intro b
  by_cases h : IsAlgebraic ℚ (b.val.toMul : K)
  · left
    rintro n hn a ⟨c, hc⟩
    let u : C := ⟨b.val.toMul, mem_algebraicClosure_iff.mpr h⟩
    let v := Units.mk0 u (fun he ↦ b.val.toMul.ne_zero (congrArg Subtype.val he))
    refine ⟨c / v, fun _ ↦ ?_⟩
    change _ = classOf n (ι (c / v) * (a.val.toMul * b.val.toMul))
    rw [map_div, show ι v = b.val.toMul from Units.ext rfl,
      mul_comm a.val.toMul, ← mul_assoc, div_mul_cancel, hc hn]
  right
  obtain ⟨f, w, hf, hd⟩ := detects b (ht b h)
  refine ⟨f, w, hf, ?_⟩
  rintro n hn a ⟨c, hc⟩
  exact hd n hn a c (hc hn)

end Nyll.NeukirchUchida.Horizontal
