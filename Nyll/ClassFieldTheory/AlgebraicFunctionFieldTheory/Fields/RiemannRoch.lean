/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparatingRationalPresentation
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusBoundedIndexFinite
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncIndexOfSpecialtyFinite

/-!
# Riemann–Roch bounds independent of the chosen rational presentation

The shared genus witness used by strong approximation also controls
bounded Artin–Schreier parameter spaces. Perfectness supplies a separating
presentation internally.
-/

@[expose] public section

open AlgebraicCurve

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Supply a Riemann–Roch bound from the actual curve function field. -/
theorem exists_genusReached [PerfectField k] [Algebra.EssFiniteType k K]
    [IsCurveOver k K] [Nonempty (Place k K)]
    [FiniteDimensional k (LSpace (0 : Divisor k K))] :
    ∃ (γ : ℤ) (D₀ : Divisor k K), RiemannGenusReachedAt γ D₀ := by
  obtain ⟨ratAlgebra, hTower, hFinite, hSeparable⟩ :=
    IsCurveOver.exists_separating_ratFunc_algebra (K := k) (F := K)
  exact exists_riemannGenusReachedAt_of_bounded
    (riemannGenusBounded_of_indexFinite
      (RationalFunctionField.indexOfSpecialtyFinite_of_ratFunc_tower k K))

end FunctionField
