/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NormClasses
public import Nyll.NeukirchUchida.KummerMap.UnitClasses
import Nyll.NeukirchUchida.Divisors.RamificationOrder
import Nyll.NeukirchUchida.Horizontal.Prolongation
import Nyll.NeukirchUchida.Positive.NormProduct
import Nyll.NeukirchUchida.Positive.PrimeValueOrder

/-! # Orders of norms in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal KummerMap WithZero

variable {R K E : Type*} [Field R] [Field K] [Field E] [Algebra R K] [Algebra R E]
    {v : Valuation R ℤᵐ⁰} {W : ValuationSubring E}

private theorem unit_product_power {ι : Type*} [Fintype ι] (σ : ι → K →ₐ[R] E)
    (hw : W.comap (algebraMap R E) = v.valuationSubring) (y : Kˣ) {m : ℕ}
    (h : ∀ V : ValuationSubring K, V.comap (algebraMap R K) = v.valuationSubring →
      classOf m y ∈ unitClasses V m) :
    ∃ b : Eˣ, W.valuation (∏ i, σ i y) = W.valuation b ^ m := by
  have hsingle (i : ι) : ∃ b : Eˣ, W.valuation (σ i y) = W.valuation b ^ m := by
    let V := W.comap (σ i).toRingHom
    have he : V.comap (algebraMap R K) = v.valuationSubring := by
      unfold V
      rw [ValuationSubring.comap_comap, ← hw]
      exact congrArg W.comap (RingHom.ext (σ i).commutes)
    obtain ⟨a, ha⟩ := (classOf_mem_unitClasses_iff V m y).mp (h V he)
    have hu := (W.valuation_comap_isEquiv (σ i).toRingHom).eq_one_iff_eq_one.mpr
      ((V.mem_unitGroup_iff _).mp ha)
    change W.valuation (σ i (↑(y / a ^ m) : K)) = 1 at hu
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_div₀, map_pow,
      map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (W.valuation.ne_zero_iff.mpr
        ((map_ne_zero _).mpr a.ne_zero)))] at hu
    exact ⟨Units.map (σ i).toRingHom.toMonoidHom a, hu⟩
  choose b hb using hsingle
  refine ⟨∏ i, b i, ?_⟩
  have hc : (↑(∏ i, b i) : E) = ∏ i, (b i : E) := map_prod (Units.coeHom E) _ _
  rw [hc, map_prod, map_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ hb i

variable [FiniteDimensional R K] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- A coherent family of prime-to-characteristic classes admitting unit representatives
at every prolongation has a norm whose order is divisible by each respective exponent.
Neither separability of the finite extension nor tameness of the place is required. -/
theorem primeTo_norm_order (a : ∀ n : ℕ, p.Coprime n → Classes n K)
    (ha : ∀ m n hm hn (d : m ∣ n), reduce d (a n hn) = a m hm)
    (h : ∀ V : ValuationSubring K, V.comap (algebraMap R K) = v.valuationSubring →
      ∀ n hn, a n hn ∈ unitClasses V n)
    (n : ℕ) (hn : p.Coprime n) (x : Rˣ) (hx : classNorm R n (a n hn) = classOf n x) :
    (n : ℤ) ∣ log (v x) := by
  obtain ⟨E, _, σ, hσ⟩ := norm_product_power R K (AlgebraicClosure R) p
  obtain ⟨W, hw⟩ := prolong (A := E) v.valuationSubring
  obtain ⟨e, he, down⟩ := primeTo_order_downstairs p hw
  have hm := hn.mul_right he
  obtain ⟨y, hy⟩ := classOf_surjective (n * e) (a _ hm)
  obtain ⟨b, hb⟩ := unit_product_power σ hw y (m := n * e)
    (fun V hV ↦ hy.symm ▸ h V hV _ hm)
  obtain ⟨m, d, hprod⟩ := hσ (y : K)
  have hv : W.valuation (algebraMap R E (Algebra.norm R (y : K))) ^ p ^ m =
      W.valuation (↑(b ^ d) : E) ^ (n * e) := by
    rw [← map_pow, hprod, map_pow, hb, Units.val_pow_eq_pow_val, map_pow, pow_right_comm]
  refine Divisors.dvd_of_class_eq (b := Units.map (Algebra.norm R) y) ?_
    (down n hn _ (b ^ d) m hv)
  rw [← hx, ← ha n _ hn hm (dvd_mul_right n e), ← hy, reduce_classOf, classNorm_classOf]

end Nyll.NeukirchUchida.Positive
