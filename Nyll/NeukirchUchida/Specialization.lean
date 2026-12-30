/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Recovering addition by specialization

Given a multiplicative map and a family of compatible residue maps, any
finite list of elements can be tested at a common place. Include the inverse of
the putative nonzero additive defect in the list to force its reduction to be
nonzero. This avoids a separate separation hypothesis.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

open Filter IsLocalRing

variable {K L ι : Type*} [Field K] [Field L]

/-- A multiplicative map compatible with residue embeddings extends uniquely to
a field embedding if every target element is integral at sufficiently many places. -/
theorem existsUnique_ringHom_of_residues (σ : Kˣ →* Lˣ)
    (F : Filter ι) [F.NeBot] (V : ι → ValuationSubring K) (W : ι → ValuationSubring L)
    (r : ∀ i, ResidueField (V i) →+* ResidueField (W i))
    (h : ∀ u : Kˣ, ∀ᶠ i in F, ∃ (a : V i) (b : W i),
      (a : K) = u ∧ (b : L) = σ u ∧ r i (residue _ a) = residue _ b)
    (hint : ∀ y : L, ∀ᶠ i in F, y ∈ W i) :
    ∃! e : K →+* L, ∀ u : Kˣ, e (u : K) = σ u := by
  classical
  let f : K →*₀ L := (WithZero.lift' ((Units.coeHom L).comp σ)).comp
    WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom
  have hu (u : Kˣ) : f (u : K) = σ u := by
    simp only [MonoidWithZeroHom.coe_comp, MulEquiv.coe_toMonoidWithZeroHom,
      Function.comp_apply, WithZero.withZeroUnitsEquiv_symm_apply, Units.ne_zero, ↓reduceDIte,
      Units.mk0_val, WithZero.lift'_coe, MonoidHom.coe_comp, Units.coeHom_apply, f]
  have hr (x : K) : ∀ᶠ i in F, ∃ (a : V i) (b : W i),
      (a : K) = x ∧ (b : L) = f x ∧ r i (residue _ a) = residue _ b := by
    by_cases hx : x = 0
    · subst x
      exact Eventually.of_forall fun i ↦ ⟨0, 0, rfl, (map_zero f).symm, by simp only [map_zero]⟩
    simpa only [← hu, Units.val_mk0] using h (Units.mk0 x hx)
  have hadd (x y : K) : f (x + y) = f x + f y := by
    by_contra hne
    let d := f (x + y) - (f x + f y)
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨i, ⟨a, b, ha, hb, hab⟩, ⟨c, k, hc, hk, hck⟩, ⟨m, n, hm, hn, hmn⟩,
      ht⟩ := ((hr x).and ((hr y).and ((hr (x + y)).and (hint d⁻¹)))).exists
    have hm' : m = a + c := Subtype.ext (hm.trans (congrArg₂ (· + ·) ha hc).symm)
    have ht' : (n - (b + k)) * (⟨d⁻¹, ht⟩ : W i) = 1 := by
      apply Subtype.ext
      change ((n : L) - ((b : L) + k)) * d⁻¹ = (1 : L)
      rw [hn, hb, hk]
      exact mul_inv_cancel₀ hd
    have h1 := congrArg (residue (W i)) ht'
    rw [map_mul, map_sub, map_add, ← hmn, ← hab, ← hck, hm', map_add, map_add,
      sub_self, zero_mul, map_one] at h1
    exact zero_ne_one h1
  let e : K →+* L := { f with map_add' := hadd }
  refine ⟨e, hu, fun g hg ↦ RingHom.ext fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp only [hx, map_zero]
  exact (hg (Units.mk0 x hx)).trans (hu (Units.mk0 x hx)).symm

/-- A multiplicative isomorphism compatible with reduction at sufficiently many places
extends uniquely to a field isomorphism. The places and the residue maps are inputs.
For each nonzero element one needs integral representatives with compatible residues
eventually along the same nontrivial filter. Applying this to inverses forces units. -/
theorem existsUnique_ringEquiv_of_residues (σ : Kˣ ≃* Lˣ)
    (F : Filter ι) [F.NeBot] (V : ι → ValuationSubring K) (W : ι → ValuationSubring L)
    (r : ∀ i, ResidueField (V i) →+* ResidueField (W i))
    (h : ∀ u : Kˣ, ∀ᶠ i in F, ∃ (a : V i) (b : W i),
      (a : K) = u ∧ (b : L) = σ u ∧ r i (residue _ a) = residue _ b) :
    ∃! e : K ≃+* L, ∀ u : Kˣ, e (u : K) = σ u := by
  have hint (y : L) : ∀ᶠ i in F, y ∈ W i := by
    by_cases hy : y = 0
    · exact Eventually.of_forall fun i ↦ hy ▸ (W i).zero_mem
    filter_upwards [h (σ.symm (Units.mk0 y hy))] with i hi
    obtain ⟨_, b, _, hb, _⟩ := hi
    rw [σ.apply_symm_apply, Units.val_mk0] at hb
    exact hb ▸ b.property
  obtain ⟨e, he, heq⟩ := existsUnique_ringHom_of_residues σ.toMonoidHom F V W r h hint
  have hs : Function.Surjective e := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp only [map_zero, hy]⟩
    refine ⟨σ.symm (Units.mk0 y hy), ?_⟩
    simpa using he (σ.symm (Units.mk0 y hy))
  refine ⟨RingEquiv.ofBijective e ⟨e.injective, hs⟩, he, fun g hg ↦ ?_⟩
  exact RingEquiv.ext fun x ↦ DFunLike.congr_fun (heq g.toRingHom hg) x

/-- In particular, every nonzero rational function over `ℚ` is defined and nonzero
at all but finitely many rational points. -/
theorem eventually_ratFunc_eval_ne_zero {z : RatFunc K} (hz : z ≠ 0) :
    ∀ᶠ a in cofinite, RatFunc.eval (RingHom.id K) a z ≠ 0 := by
  filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite (RatFunc.num_ne_zero hz),
    Polynomial.eventually_eval_ne_zero_cofinite z.denom_ne_zero] with a hn hd
  simpa only [RatFunc.eval, Polynomial.eval₂_id] using div_ne_zero hn hd

/-- Evaluations at infinitely many points separate rational functions, even if the
set of test points initially contains poles. -/
theorem ratFunc_eq_of_infinite_eval_eq {x y : RatFunc K}
    (h : Set.Infinite {a | RatFunc.eval (RingHom.id K) a x = RatFunc.eval (RingHom.id K) a y}) :
    x = y := by
  by_contra hne
  obtain ⟨a, he, hz, hy⟩ := ((frequently_cofinite_iff_infinite.mpr h).and_eventually
    ((eventually_ratFunc_eval_ne_zero (sub_ne_zero.mpr hne)).and
      (Polynomial.eventually_eval_ne_zero_cofinite y.denom_ne_zero))).exists
  have hadd := RatFunc.eval_add (RingHom.id K) a (x := x - y) (y := y)
    (RatFunc.eval₂_denom_ne_zero hz) (by simpa only [Polynomial.eval₂_id] using hy)
  rw [sub_add_cancel, he] at hadd
  exact hz (add_right_cancel (hadd.symm.trans (zero_add _).symm))

end Nyll.NeukirchUchida
