module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameOpenCharacteristicPrimaryTorsion
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameOpenPrimeToCharTorsion
public import Nyll.ProCGroups.GroupTheory.PrimeTorsionCriterion
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbTorsionFreeEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-!
# Ab-torsion-freeness of the original tame curve group

Every prime torsion equation in every original open subgroup is eliminated by its actual
primary character argument. Base-point transport retains the original tame category. No
ab-torsion-freeness assumption is added.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme}
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)

/-- Every actual open subgroup of the original tame curve group has
torsion-free abelianization, in every characteristic. -/
theorem isAbTorsionFree_tame_fundamentalGroup_generic :
    IsAbTorsionFree (π₁ᵗ(M.toBase, j, η)) := by
  intro H
  apply isMulTorsionFree_of_prime_torsion_trivial
  intro p hp a ha
  let : Fact p.Prime := ⟨hp⟩
  by_cases hz : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
    exact tame_openSubgroup_abelianization_eq_one_of_pow_prime M j p H a ha
  · exact tame_openSubgroup_abelianization_eq_one_of_pow_prime_of_isUnit
      M j p (isUnit_iff_ne_zero.mpr hz) H a ha

/-- The original tame curve group is ab-torsion-free at every original
geometric base point, without a characteristic restriction. -/
theorem isAbTorsionFree_tame_fundamentalGroup_any_point
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    IsAbTorsionFree (π₁ᵗ(M.toBase, j, geom)) := by
  obtain ⟨t⟩ := FiniteEtale.nonempty_fiber_iso geom η
  exact IsAbTorsionFree.of_continuousMulEquiv (tameBasepointChange M.toBase j t)
    (isAbTorsionFree_tame_fundamentalGroup_generic M j)

end AnabelianGeometry
