/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.BoundedMarkedEquationCoeffPole
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleAffineChartBasis

/-! # Spanning literal marked equations by normalized pole functions -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The actual finite equation family has a pole bound such that any complete
family of functions at that bound spans every affine coefficient. This
allows the family to be chosen from a normalized integral basis. -/
theorem exists_singlePoleCoefficientSpan_of_complete_family
    {K E V : Type u} [Field K] [Finite E] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (equations : E → MvPolynomial V Γ(C, U)) (minimum : ℕ) :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    let _ : Algebra K Γ(C, U) := algebraOfHom c U
    let _ : IsScalarTower K Γ(C, U) C.functionField := affineChart_functionField_scalarTower c U
    ∀ P : Place K C.functionField, (U : Set C) = {pointOfPlace c P}ᶜ →
      ∃ n : ℕ, minimum ≤ n ∧
        ∀ {J : Type u} (basis : J → Γ(C, U)),
          Submodule.map
            ((Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K)
            (Submodule.span K (Set.range basis)) = LSpace (Finsupp.single P (n : ℤ)) →
          ∀ e d, (equations e).coeff d ∈ Submodule.span K (Set.range basis) := by
  intro fieldAlgebra chartAlgebra chartTower P hP
  obtain ⟨n, hn, hBound⟩ :=
    exists_singlePoleBound_of_equationCoefficients c U hU equations minimum P hP
  refine ⟨n, hn, ?_⟩
  intro J basis hSpan e d
  have hmem := hBound e d
  rw [← hSpan] at hmem
  obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hmem
  have hz' : z = (equations e).coeff d := C.germToFunctionField_injective U he
  exact hz' ▸ hz

end AnabelianGeometry.WeightFiltration
