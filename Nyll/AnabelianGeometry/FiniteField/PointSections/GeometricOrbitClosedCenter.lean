/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverGeometricOrbitSeparation
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints

/-! # Recovering the closed center of a hyperbolic first-cover decomposition group -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open EtaleFundamentalGroups.Inertia TopologicalSpace

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C U : Scheme} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [CompactSpace U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ C) [IsOpenImmersion j]
  [GeometricallyConnected (j ≫ c)]

local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) η
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))

/-- The stabilizers determine the underlying closed center. Equality of
first-cover points within the same geometric orbit is unnecessary. -/
theorem firstCoverNormalizationBase_eq_of_stabilizers
    (hHyper : 2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card (GeometricBoundaryPoint k κ c j))
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C))
    (hy : IsClosed ({firstCoverNormalizationBase j Ω π y} : Set C))
    (hD : MulAction.stabilizer P x = MulAction.stabilizer P y) :
    firstCoverNormalizationBase j Ω π x = firstCoverNormalizationBase j Ω π y := by
  have horbit : firstCoverGeometricNormalizationOrbit j Ω π x =
      firstCoverGeometricNormalizationOrbit j Ω π y := by
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    obtain ⟨z', rfl⟩ := Quotient.exists_rep y
    exact firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq
      k κ Ω c j (by omega) z z' hx hy hD
  obtain ⟨a, rfl⟩ := (firstCoverGeometricNormalizationOrbit_eq_iff j Ω π x y).mp horbit
  exact (firstCoverNormalizationBase_smul j Ω π a.val x).symm

end AnabelianGeometry.FiniteField
