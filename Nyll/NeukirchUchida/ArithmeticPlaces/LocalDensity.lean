/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.Approximation
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Density of the global algebraic closure in the local one

Approximate the minimal polynomial of a local element by a monic polynomial
over the dense base field. Its roots lie in the given algebraically closed
field, and one of them approximates the specified element.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open Polynomial

variable {K L A B : Type*} [Field K] [NormedField L] [Field A] [NormedField B]
    [Algebra K L] [Algebra K A] [NormedAlgebra L B]

/-- The chosen global embedding has dense image in the algebraic extension
of the completed field. -/
theorem denseRange_of_algebraic [IsAlgClosed A] [Algebra.IsAlgebraic L B]
    (h : DenseRange (algebraMap K L)) (j : A →+* B)
    (hj : ∀ x : K, j (algebraMap K A x) = algebraMap L B (algebraMap K L x)) :
    DenseRange j := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  let f := minpoly L x
  have hf := minpoly.monic (Algebra.IsIntegral.isIntegral (R := L) x)
  have hn : f.natDegree ≠ 0 := (minpoly.natDegree_pos
    (Algebra.IsIntegral.isIntegral (R := L) x)).ne'
  let m := max ‖x‖ 1
  have hm : 0 < m := lt_max_of_lt_right one_pos
  let ε := (r / m) ^ f.natDegree / ((f.natDegree : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨g, hg, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt h hf hε
  have he : (g.map (algebraMap K L)).map (algebraMap L B) =
      (g.map (algebraMap K A)).map j := by
    have ht : j.comp (algebraMap K A) = (algebraMap L B).comp (algebraMap K L) := RingHom.ext hj
    rw [Polynomial.map_map, Polynomial.map_map, ht]
  have hs := (IsAlgClosed.splits (g.map (algebraMap K A))).map j
  rw [← he] at hs
  obtain ⟨y, hy, hxy⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval L x)
    hf (hg.map _) ((g.natDegree_map _).trans hdeg.symm) hcoeff hs
  rw [aroots_def, he, (IsAlgClosed.splits _).roots_map, Multiset.mem_map] at hy
  obtain ⟨a, _, rfl⟩ := hy
  refine ⟨a, ?_⟩
  have hr' : (((f.natDegree : ℝ) + 1) * ε) ^ ((f.natDegree : ℝ)⁻¹) * m = r := by
    have ht : ((f.natDegree : ℝ) + 1) * ε = (r / m) ^ f.natDegree :=
      mul_div_cancel₀ _ (by positivity)
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hr hm).le,
      mul_inv_cancel₀ (by exact_mod_cast hn), Real.rpow_one, div_mul_cancel₀ _ hm.ne']
  rw [dist_eq_norm_sub]
  exact hxy.trans_eq hr'

/-- A local Galois automorphism preserves the norm by the minimal
polynomial formula for the spectral norm. -/
theorem norm_galois_apply {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [NormedAlgebra F B] [Algebra.IsAlgebraic F B] (σ : Gal(B/F)) (x : B) :
    ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm F, NormedAlgebra.norm_eq_spectralNorm F x]
  simp only [spectralNorm, minpoly.algEquiv_eq]

end Nyll.NeukirchUchida.ArithmeticPlaces
