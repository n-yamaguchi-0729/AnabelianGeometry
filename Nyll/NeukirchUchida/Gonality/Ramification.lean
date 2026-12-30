/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Parameter

/-! # Orders of elements fixed by inertia -/

public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve IntermediateField IsLocalRing Horizontal WithZero

variable {k F M A : Type*} [Field k] [Field F] [Field M] [Field A]
    [Algebra k M] [Algebra M A] {w : Place k M} {U : ValuationSubring A}

/-- Prolong the discrete order to the closure, retaining the equivalence
on the curve and residue characteristic zero. -/
theorem prolong_place [CharZero k] (w : Place k M) :
    ∃ U : ValuationSubring A, CharZero (ResidueField U) ∧
      (U.valuation.comap (algebraMap M A)).IsEquiv w.adicValuation := by
  obtain ⟨U, he⟩ := prolong (A := A) w.toValuationSubring
  have : CharZero (ResidueField (U.comap (algebraMap M A))) := by
    rw [he]
    exact charZero_of_injective_algebraMap (algebraMap k w.ResidueField).injective
  refine ⟨U, charZero_of_injective_algebraMap
    (algebraMap (ResidueField (U.comap (algebraMap M A))) (ResidueField U)).injective, ?_⟩
  rw [Valuation.isEquiv_iff_valuationSubring, w.adicValuation_valuationSubring, ← he]
  ext x
  exact (Valuation.mem_valuationSubring_iff _ _).trans (U.valuation_le_one_iff _)

variable [Algebra k F] [Algebra F M] [Algebra F A] [IsScalarTower k F M]
    [IsScalarTower F M A] [IsAlgClosure F A] [CharZero A] [CharZero (ResidueField U)]

omit [IsAlgClosure F A] in
private theorem inertia_fixes_quotient {x u : A} {n : ℕ} [NeZero n]
    (hu : U.valuation (u / x) = 1) (hx : x ≠ 0)
    (hp : ∀ g : Gal(A/F), (g u) ^ n = u ^ n)
    (h : ∀ g ∈ U.inertiaSubgroup F, g.val x = x) :
    ∀ g ∈ U.inertiaSubgroup F, g.val u = u := by
  intro g hg
  have he : g.val (u / x) = u / x := by
    refine fixed_radical_of_residue F U hu g (n := n) ?_ ?_
    · rw [map_div₀, div_pow, hp, h g hg, div_pow]
    intro a _
    rw [← residueAction_ker, MonoidHom.mem_ker] at hg
    exact DFunLike.congr_fun hg (residue U a)
  rw [map_div₀, h g hg] at he
  simpa only [div_mul_cancel₀ _ hx] using congrArg (· * x) he

/-- An element fixed by the whole local inertia has integral order when
the rational parameter has order one. No bound on ramification in the
ambient cover is required. -/
theorem ord_dvd_of_inertia (he : (U.valuation.comap (algebraMap M A)).IsEquiv w.adicValuation)
    {s : F} (hs : k⟮s⟯ = ⊤) {a : k}
    (ht : 0 < w.ord (algebraMap F M (s - algebraMap k F a)))
    {x : M} (hx : x ≠ 0)
    (h : ∀ g ∈ U.inertiaSubgroup F, g.val (algebraMap M A x) = algebraMap M A x) :
    w.ord (algebraMap F M (s - algebraMap k F a)) ∣ w.ord x := by
  let t := s - algebraMap k F a
  let n := (w.ord (algebraMap F M t)).toNat
  have hn : (n : ℤ) = w.ord (algebraMap F M t) := Int.toNat_of_nonneg ht.le
  have hn' : 0 < n := by
    change 0 < w.ord (algebraMap F M t) at ht
    omega
  have : NeZero n := ⟨hn'.ne'⟩
  have ht₀ : algebraMap F M t ≠ 0 := by
    change 0 < w.ord (algebraMap F M t) at ht
    rintro e
    rw [e, w.ord_zero] at ht
    exact lt_irrefl _ ht
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F A (t ^ w.ord x)) hn'
  have h₀ := (map_ne_zero (algebraMap M A)).mpr hx
  have hu₀ : u ≠ 0 := by
    intro e
    rw [e, zero_pow hn'.ne'] at hu
    exact (map_ne_zero _).mpr (zpow_ne_zero _ ((map_ne_zero _).mp ht₀)) hu.symm
  have hp (g : Gal(A/F)) : (g u) ^ n = u ^ n := by rw [← map_pow, hu, g.commutes]
  have hv : U.valuation (u / algebraMap M A x) = 1 := by
    rw [← pow_eq_one_iff_of_nonneg zero_le hn'.ne', ← map_pow, div_pow, hu,
      IsScalarTower.algebraMap_apply F M A, ← map_pow, ← map_div₀]
    apply he.eq_one_iff_eq_one.mpr
    rw [map_zpow₀, map_div₀, div_eq_one_iff_eq (w.adicValuation_ne_zero (pow_ne_zero _ hx)),
      w.adicValuation_eq_exp_neg_ord (zpow_ne_zero _ ht₀),
      w.adicValuation_eq_exp_neg_ord (pow_ne_zero _ hx), ← zpow_natCast, w.ord_zpow, w.ord_zpow,
      hn, mul_comm]
  have : CharZero F := RingHom.charZero (algebraMap F A)
  obtain ⟨b, hb⟩ := exists_base_value_of_inertia F U hu₀ hp (inertia_fixes_quotient hv h₀ hp h)
  rw [map_div₀, div_eq_one_iff_eq (U.valuation.ne_zero_iff.mpr hu₀)] at hb
  rw [map_div₀, div_eq_one_iff_eq (U.valuation.ne_zero_iff.mpr h₀)] at hv
  have heq : w.adicValuation (algebraMap F M b) = w.adicValuation x := by
    apply he.eq_iff.mp
    change U.valuation (algebraMap M A (algebraMap F M b)) = U.valuation (algebraMap M A x)
    rw [← IsScalarTower.algebraMap_apply F M A, hb, hv]
  have ho : w.ord (algebraMap F M b) = w.ord x := congrArg (fun z ↦ -log z) heq
  rw [← ho]
  exact ord_dvd w hs ht b

end Nyll.NeukirchUchida.Gonality
