/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.RootBound
public import Mathlib.Analysis.Polynomial.Basic

/-!
# Growth at infinity of roots

The maximum of the degrees in the parameter of the lower coefficients
bounds the polynomial growth of every root. No regularity of the
choice of root is required for this estimate.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Filter Polynomial Asymptotics Bornology

variable {K : Type*} [Field K] [Algebra K ℂ]

/-- An exponent controlling the growth of the roots of a monic family. -/
noncomputable def rootGrowthDegree (P : K[X][X]) : ℕ :=
  (Finset.range P.natDegree).sup fun i ↦ (P.coeff i).natDegree

/-- Polynomial growth of the continuous root majorant at infinity. -/
theorem rootMajorant_isBigO (P : K[X][X]) :
    rootMajorant P =O[cobounded ℂ] (fun z ↦ z ^ rootGrowthDegree P) := by
  unfold rootMajorant
  apply IsBigO.add
  · refine IsBigO.fun_sum (A := fun i (z : ℂ) ↦ ‖aeval z (P.coeff i)‖) ?_
    intro i hi
    have hd : ((P.coeff i).map (algebraMap K ℂ)).natDegree ≤ rootGrowthDegree P := by
      exact natDegree_map_le.trans (Finset.le_sup (f := fun j ↦ (P.coeff j).natDegree) hi)
    have h := ((P.coeff i).map (algebraMap K ℂ)).isBigO_cobounded_pow_natDegree
    simpa only [eval_map_algebraMap] using
      (h.trans (isBigO_pow_pow_cobounded_of_le hd)).norm_left
  · refine (isBigO_const_one ℂ (1 : ℝ) _).trans ?_
    simpa only [pow_zero] using
      isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le (rootGrowthDegree P))

/-- A function satisfying the monic equation off finitely many points
grows at most as a fixed power of the parameter at infinity. -/
theorem isBigO_pow_of_eventually_integral {P : K[X][X]} (hm : P.Monic) {g : ℂ → ℂ}
    (hp : ∀ᶠ z in cofinite, P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom (g z) = 0) :
    g =O[cobounded ℂ] (fun z ↦ z ^ rootGrowthDegree P) := by
  refine IsBigO.trans ?_ (rootMajorant_isBigO P)
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hp.filter_mono (Bornology.le_cofinite ℂ)] with z hz
  rw [one_mul, Real.norm_eq_abs]
  exact (norm_le_rootMajorant hm hz).trans (le_abs_self _)

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
