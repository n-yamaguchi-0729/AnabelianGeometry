/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Basic

/-!
# Detecting equality of algebraic integers by divisibility of translates
-/

public section

namespace Nyll.NeukirchUchida

open Filter
open scoped NumberField

/-- If each integer translate of `x` divides the corresponding translate of `y`,
then `x = y`. Otherwise the nonconstant polynomial `Norm(T - x)` would take values
among the finitely many integer divisors of `Norm(y - x)`. -/
theorem eq_of_sub_int_dvd {K : Type*} [Field K] [NumberField K] {x y : 𝓞 K}
    (h : ∀ n : ℤ, x - n ∣ y - n) : x = y := by
  by_contra hne
  let d := Algebra.norm ℤ (y - x)
  have hd : d ≠ 0 := Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let p := (Algebra.lmul ℤ (𝓞 K) x).charpoly
  have hp : p.natDegree ≠ 0 := by
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_pos.ne'
  have := p.tendstoCofinite_of_natDegree_ne_zero hp
  obtain ⟨n, hn⟩ := ((TendstoCofinite.tendsto_cofinite p.eval).eventually
    (Set.finite_Icc (-|d|) |d|).eventually_cofinite_notMem).exists
  have hn' : p.eval n ∣ d := by
    have he : p.eval n = Algebra.norm ℤ (algebraMap ℤ (𝓞 K) n - x) := by
      rw [Algebra.norm_apply, map_sub (Algebra.lmul ℤ (𝓞 K)), AlgHom.commutes,
        LinearMap.eval_charpoly]
    rw [he, algebraMap_int_eq]
    apply map_dvd
    change (n : 𝓞 K) - x ∣ y - x
    rw [← neg_sub x, neg_dvd]
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (h n) (dvd_refl (x - n))
  exact hn (abs_le.mp (Int.le_abs_of_dvd hd ((abs_dvd _ _).mpr hn')))

end Nyll.NeukirchUchida
