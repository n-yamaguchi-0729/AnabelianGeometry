module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameCharacteristicPrimaryTorsion
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurvePrimeToCharTorsion
public import Nyll.ProCGroups.GroupTheory.PrimeTorsionCriterion
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-!
# Torsion-freeness of the original tame abelianization

At an invertible prime the actual tame comparison identifies the primary quotient with the
computed p-adic product. At the characteristic prime, actual tame character descent and
proper Witt lifting eliminate torsion. The conclusion is transported to the original
geometric base point. This file does not assert the stronger all-open-subgroup property.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme}
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)

/-- The original tame full abelianization has no torsion, in any characteristic. -/
theorem isMulTorsionFree_tame_abelianization_generic :
    IsMulTorsionFree (TopologicalAbelianization (π₁ᵗ(M.toBase, j, η))) := by
  let G := π₁ᵗ(M.toBase, j, η)
  have : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  apply isMulTorsionFree_of_prime_torsion_trivial
  intro p hp a ha
  let : Fact p.Prime := ⟨hp⟩
  by_cases hz : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
    exact tame_curve_abelianization_eq_one_of_pow_prime M j p a ha
  · have : IsMulTorsionFree (AbelianProPQuotient p (π₁ᵉᵗ(η))) :=
      GeometricFundamentalGroup.isMulTorsionFree_abelianProP_curve_of_isUnit
        M j p (isUnit_iff_ne_zero.mpr hz) η
    let e := tameAbelianProPEquivOfIsUnit M.toBase j p (isUnit_iff_ne_zero.mpr hz) η
    have : IsMulTorsionFree (AbelianProPQuotient p G) :=
      Function.Injective.isMulTorsionFree e.symm.toMulEquiv.toMonoidHom e.symm.injective
    apply eq_one_of_prime_torsion_of_primaryQuotient_eq_one a ha
    let q := QuotientGroup.mk'
      (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization G))
    apply (pow_eq_one_iff_left hp.ne_zero).mp
    change q a ^ p = 1
    rw [← map_pow, ha, map_one]

/-- Torsion-freeness holds at the original geometric base point, with no
characteristic or chosen-primary-quotient hypothesis. -/
theorem isMulTorsionFree_tame_abelianization_any_point
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    IsMulTorsionFree (TopologicalAbelianization (π₁ᵗ(M.toBase, j, geom))) := by
  obtain ⟨t⟩ := FiniteEtale.nonempty_fiber_iso geom η
  have : IsMulTorsionFree (TopologicalAbelianization (π₁ᵗ(M.toBase, j, η))) :=
    isMulTorsionFree_tame_abelianization_generic M j
  let E := TopologicalAbelianization.congr (tameBasepointChange M.toBase j t)
  exact Function.Injective.isMulTorsionFree E.toMulEquiv.toMonoidHom E.injective

end AnabelianGeometry
