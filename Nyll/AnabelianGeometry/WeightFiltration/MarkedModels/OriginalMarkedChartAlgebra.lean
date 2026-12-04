/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The original chart uses the literal coefficient algebra

The original chart and the marked finite-stage construction use the same coefficient
morphism. Its original structural equality identifies the actual algebra values, so later
dependent propositions can be transported without replacing the original place or its
coefficient dictionary.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]
  {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]

/-- The original geometric chart's coefficient algebra is the algebra
of the same literal pullback projection used by its marked finite stages. -/
theorem originalGeometricOpen_algebra_eq_projection :
    originalGeometricOpen_algebra k κ c j =
      (baseToFunctionField (pullback.fst (Spec.algebraMap k κ) (j ≫ c))).toAlgebra := by
  exact congrArg
    (fun q : (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme) ⟶ Spec (.of κ) =>
      (baseToFunctionField q).toAlgebra)
    (originalGeometricOpen_structure k κ c j)

end EtaleFundamentalGroups.Tame
