/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SmoothCurveHyperbolicity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.ThreeStepHyperbolicCurveReconstruction

/-! # Three-step reconstruction without a specified compactification -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

/-- An isomorphism of the marked three-step quotients determines a
smooth separated finite-type hyperbolic curve over a finite field up to
scheme isomorphism. Neither a proper model nor target hyperbolicity is
required as input, and type (1,1) is included. -/
theorem finiteField_threeStep_smooth_scheme_isomorphism
    (k κ : Type) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ] {X Y : Scheme}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] [IsSeparated f] [QuasiCompact f]
    [SmoothOfRelativeDimension 1 g] [GeometricallyIntegral g] [IsSeparated g] [QuasiCompact g]
    {Ω Λ : Type} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (hhyper : GeometricallyHyperbolic k κ f) :
    let πX := arithmeticFundamentalGroupHom k κ f x
    let πY := arithmeticFundamentalGroupHom k κ g y
    ∀ (e : ArithmeticThreeStepQuotient πX.toMonoidHom.ker ≃ₜ*
        ArithmeticThreeStepQuotient πY.toMonoidHom.ker),
      (∀ z, arithmeticThreeStepProjection πY (e z) = arithmeticThreeStepProjection πX z) →
        Nonempty (X ≅ Y) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton g
  let : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
  let : Algebra k Y.functionField := (baseToFunctionField g).toAlgebra
  obtain ⟨M, j, hj, hjBase, hM⟩ := exists_geometricallyIntegral_curveModel_openImmersion k f
  obtain ⟨N, i, hi, hiBase, hN⟩ := exists_geometricallyIntegral_curveModel_openImmersion k g
  have : QuasiCompact (j ≫ M.toBase) := by rw [hjBase]; infer_instance
  have hh := (geometricallyHyperbolic_iff k κ M.toBase j).mp (hjBase.symm ▸ hhyper)
  have h := finiteField_threeStep_hyperbolic_scheme_isomorphism
    k κ M.toBase N.toBase j i x y hh
  rw [hjBase, hiBase] at h
  exact h

end AnabelianGeometry.FiniteField
