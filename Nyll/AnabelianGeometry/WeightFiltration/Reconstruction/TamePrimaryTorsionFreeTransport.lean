/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.TamePrimaryTorsionFree
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-! # Transport of torsion-freeness between geometric tame fibres -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory
open EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- An actual comparison of topological abelianizations transports
torsion-freeness on the geometric p-adic quotient. -/
theorem abelianProP_padic_isTorsionFree_of_abelianEquiv
    (p : ℕ) [Fact p.Prime] {G H : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H]
    [Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p H))]
    (e : TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H) :
    Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p G)) := by
  let E : AbelianProPQuotient p G ≃ₜ* AbelianProPQuotient p H :=
    residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) e
  let L := continuousHom_padicLinearMap p (AbelianProPQuotient.hasOpenNormalBasisInClass p G)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p H)
    (ContinuousMonoidHom.toContinuousMonoidHom E)
  have hL : Function.Injective L := E.injective
  exact hL.moduleIsTorsionFree L L.map_smul

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The native tame abelian pro-primary group at a specified geometric
point is p-adically torsion-free, in either residue characteristic. -/
theorem tame_abelianProP_padic_isTorsionFree_at_point
    {k F Ω : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    [Field Ω] [IsSepClosed Ω]
    (M : CurveModel k F) {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (p : ℕ) [Fact p.Prime] (x : Spec (.of Ω) ⟶ X) :
    Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, x)))) := by
  let y := X.genericExtensionMorphism (SeparableClosure X.functionField)
  let : Module.IsTorsionFree ℤ_[p]
      (Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, y)))) :=
    tame_abelianProP_padic_isTorsionFree_each_prime M j p
  obtain ⟨t⟩ := nonempty_fiber_iso x y
  let e := TwoPrimeSet.primaryCongr p (tameBasepointChange M.toBase j t)
  let L := continuousHom_padicLinearMap p (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
    (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
    (ContinuousMonoidHom.toContinuousMonoidHom e)
  have hL : Function.Injective L := by
    intro a b h
    exact Additive.toMul.injective (e.injective (congrArg Additive.toMul h))
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a v h
  have hz : a • L v = 0 := (L.map_smul a v).symm.trans ((congrArg L h).trans L.map_zero)
  exact (smul_eq_zero.mp hz).imp_right (fun h => hL (h.trans L.map_zero.symm))

end AnabelianGeometry.WeightFiltration
