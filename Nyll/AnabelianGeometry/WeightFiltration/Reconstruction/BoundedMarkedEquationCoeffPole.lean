/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedSinglePoleFiniteFamily
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # A pole bound for the actual marked equation coefficients -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus
open AlgebraicCurves.RelativeDivisors CategoryTheory

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The coefficients of the actual finite marked equation family admit one
bound at the distinguished pole, including the coefficients of degree zero. -/
theorem exists_singlePoleBound_of_equationCoefficients
    {K E V : Type u} [Field K] [Finite E] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (equations : E → MvPolynomial V Γ(C, U)) (minimum : ℕ) :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    ∀ P : Place K C.functionField, (U : Set C) = {pointOfPlace c P}ᶜ →
      ∃ n : ℕ, minimum ≤ n ∧ ∀ e d,
        algebraMap Γ(C, U) C.functionField ((equations e).coeff d) ∈
          LSpace (Finsupp.single P (n : ℤ)) := by
  classical
  intro hField P hP
  let : Fintype E := Fintype.ofFinite E
  let I := Σ e : E, (equations e).support
  let a (i : I) := (equations i.1).coeff i.2.val
  obtain ⟨n, hn, hb⟩ :=
    exists_common_singlePoleBound_of_affineSections c U hU a minimum P hP
  refine ⟨n, hn, fun e d => ?_⟩
  by_cases hd : d ∈ (equations e).support
  · exact hb ⟨e, ⟨d, hd⟩⟩
  · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
    exact Submodule.zero_mem _

end AnabelianGeometry.WeightFiltration
