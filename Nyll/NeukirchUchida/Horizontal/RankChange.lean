/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.IndependentValues
public import Mathlib.RingTheory.Valuation.Algebraic
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-!
# Value rank under restriction

The value rank witness descends through any algebraic extension. A family
independent modulo squares transports along a field isomorphism.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

variable {K E : Type*} [Field K] [Field E] {d : ℕ} {V : ValuationSubring E}

/-- Algebraic extensions introduce no new rationally independent values. -/
theorem ValueIndependent.descend (K : Type*) [Field K] [Algebra K E] [Algebra.IsAlgebraic K E]
    {x : Fin d → Eˣ} (h : ValueIndependent V x) :
    ∃ y : Fin d → Kˣ, ValueIndependent (V.comap (algebraMap K E)) y := by
  choose n a hn _ ha using fun i ↦
    V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) (x i : E))
  have ha₀ (i) : a i ≠ 0 := by
    exact (map_ne_zero _).mp (V.valuation.ne_zero_iff.mp
      ((ha i).symm.trans_ne (pow_ne_zero _ (V.valuation.ne_zero_iff.mpr (x i).ne_zero))))
  let y (i) := Units.mk0 (a i) (ha₀ i)
  refine ⟨y, fun e he i ↦ ?_⟩
  have h₁ := (V.valuation_comap_isEquiv (algebraMap K E)).eq_one_iff_eq_one.mpr
    (((V.comap (algebraMap K E)).mem_unitGroup_iff _).mp he)
  have h₂ : (∏ j, x j ^ ((n j : ℤ) * e j)) ∈ V.unitGroup := by
    rw [V.mem_unitGroup_iff]
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀,
      zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, ha]
    simpa only [Valuation.comap_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val,
      map_prod, map_zpow₀, y, Units.val_mk0] using h₁
  exact (mul_eq_zero.mp (h _ h₂ i)).resolve_left (Int.ofNat_ne_zero.mpr (hn i).ne')

/-- Square independence is preserved under an isomorphism. -/
theorem SquareIndependent.map_of_surjective (f : K →+* E) (hf : Function.Surjective f)
    {x : Fin d → Kˣ} (h : SquareIndependent (V.comap f) x) :
    ∃ y : Fin d → Eˣ, SquareIndependent V y := by
  let u := Units.map f.toMonoidHom
  refine ⟨u ∘ x, fun e a ha ↦ ?_⟩
  obtain ⟨b, hb⟩ := hf a.val
  let z := Units.mk0 b ((map_ne_zero f).mp (hb.trans_ne a.ne_zero))
  have hz : a = u z := Units.ext hb.symm
  rw [hz, ← map_pow] at ha
  have he : (∏ i, (u ∘ x) i ^ e i) = u (∏ i, x i ^ e i) := by
    simp only [Function.comp_apply, map_prod, map_zpow]
  rw [he, ← map_mul, V.mem_unitGroup_iff] at ha
  exact h e z ((V.valuation_comap_isEquiv f).eq_one_iff_eq_one.mp ha)

end Nyll.NeukirchUchida.Horizontal
