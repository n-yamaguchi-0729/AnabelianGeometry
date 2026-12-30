/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitScale
public import Nyll.NeukirchUchida.Local.UnitRigidity
public import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-! # Automatic preservation of discrete valuations on local fields -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory WithZero

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- A surjective integer valuation on the underlying field is necessarily
the given normalized valuation. -/
theorem integer_valuation_unique (w : Valuation K ℤᵐ⁰) (hw : Function.Surjective w) :
    w = localIntegerValuation K := by
  let v := localIntegerValuation K
  obtain ⟨t, ht⟩ := localIntegerValuation_surjective K (exp (-1))
  change v t = exp (-1) at ht
  have ht₀ := v.ne_zero_iff.mp (ht.trans_ne exp_ne_zero)
  have hu (x : K) (hx : v x = 1) := unit_of_integer_valuation w hx
  have ht' : w t = v t := by
    rw [← exp_log (w.ne_zero_iff.mpr ht₀), map_uniformizer v w hw hu ht, ht]
  apply Valuation.ext
  intro x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  let m := log (v x)
  have hv : v (x * t ^ m) = 1 := by
    rw [map_mul, map_zpow₀, ht, ← exp_log (v.ne_zero_iff.mpr hx), ← exp_zsmul, ← exp_add]
    rw [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one, add_neg_cancel, exp_zero]
  have h := (hu _ hv).trans hv.symm
  rw [map_mul, map_zpow₀, ht', map_mul, map_zpow₀] at h
  exact mul_right_cancel₀ (zpow_ne_zero m (v.ne_zero_iff.mpr ht₀)) h

/-- An abstract field isomorphism preserves the normalized valuations.
Neither continuity nor agreement on a coefficient field is assumed. -/
theorem valuation_equiv (τ : L ≃+* K) (x : L) :
    localIntegerValuation K (τ x) = localIntegerValuation L x := by
  have h := integer_valuation_unique ((localIntegerValuation K).comap τ.toRingHom)
    ((localIntegerValuation_surjective K).comp τ.surjective)
  exact DFunLike.congr_fun h x

/-- Any rank-one discrete valuation on a local field determines the same
valuation ring. This applies also to non-normalized extension valuations. -/
theorem discrete_le_one_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] (x : K) :
    v x ≤ 1 ↔ localIntegerValuation K x ≤ 1 := by
  let f := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v
  have hs : Function.Surjective v.restrict :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective v.toMonoidWithZeroHom
  have hw := integer_valuation_unique
    (Valuation.map (.ofClass f) v.restrict) (by
    intro y
    obtain ⟨x, hx⟩ := f.surjective y
    obtain ⟨t, rfl⟩ := hs x
    exact ⟨t, hx⟩)
  rw [← hw, ← v.restrict_le_one_iff]
  change v.restrict x ≤ 1 ↔ f (v.restrict x) ≤ 1
  rw [← map_one f]
  exact f.toOrderIso.le_iff_le.symm

/-- Semilinear field isomorphisms preserve the valuation rings for any
two choices of rank-one discrete valuations. -/
theorem valuation_ring_iff {Γ Δ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Δ] (v : Valuation K Γ) (w : Valuation L Δ)
    [v.IsRankOneDiscrete] [w.IsRankOneDiscrete] (τ : L ≃+* K) (x : L) :
    v (τ x) ≤ 1 ↔ w x ≤ 1 := by
  rw [discrete_le_one_iff, discrete_le_one_iff w, valuation_equiv]

end Nyll.NeukirchUchida.Local
