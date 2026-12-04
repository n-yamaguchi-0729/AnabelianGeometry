/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.JacobianVarieties.Albanese.GenusOneTateComparison

/-! # Commutativity of the fundamental group of a proper genus-one curve -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace JacobianVarieties.Albanese

/-- The geometric fundamental group of a proper smooth genus-one curve is
commutative at every geometric point. The genus is that of the original
function field over its algebraically closed coefficient field. -/
theorem fundamentalGroup_mul_comm_of_genusFF_eq_one
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {C : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of K))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (hg : let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
      genusFF K C.functionField = 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ C)
    (a b : π₁ᵉᵗ(x)) : a * b = b * a := by
  let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K c
  have hcoh : Module.finrank K (V.structureSheafSections c).H1 = 1 :=
    (AlgebraicCurve.finite_H0_H1_structureSheaf_of_isAlgClosed V c).2.2.2.trans hg
  obtain ⟨_, _, _, _, _, _, _, _, hT⟩ := exists_fullTate_equiv_of_finrank_H1_eq_one C c V hcoh
  obtain ⟨T⟩ := hT Ω x
  apply T.injective
  rw [map_mul, map_mul, mul_comm]

end JacobianVarieties.Albanese
