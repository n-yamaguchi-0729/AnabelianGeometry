/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurvePrimeToCharTorsion
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison

/-! # Torsion-free p-adic tame curve quotients at every prime -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory
open EtaleFundamentalGroups.Tame
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- Each actual abelian pro-primary tame quotient of a geometric curve is
p-adic torsion-free, including in residue characteristic zero. -/
theorem tame_abelianProP_padic_isTorsionFree_each_prime
    {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (M : CurveModel k F) {X : Scheme} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (p : ℕ) [Fact p.Prime] :
    Module.IsTorsionFree ℤ_[p] (Additive (AbelianProPQuotient p
      (π₁ᵗ(M.toBase, j, X.genericExtensionMorphism (SeparableClosure X.functionField))))) := by
  by_cases h : (p : k) = 0
  · let : CharP k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h
    exact tame_abelianProP_padic_isTorsionFree p M j
  · let x := X.genericExtensionMorphism (SeparableClosure X.functionField)
    have hu : IsUnit (p : k) := isUnit_iff_ne_zero.mpr h
    let : IsMulTorsionFree (AbelianProPQuotient p (Aut (fiber x))) :=
      GeometricFundamentalGroup.isMulTorsionFree_abelianProP_curve_of_isUnit M j p hu x
    let e := tameAbelianProPEquivOfIsUnit M.toBase j p hu x
    apply padic_isTorsionFree_of_prime_nsmul p
    intro a ha
    apply Additive.toMul.injective
    apply e.symm.injective
    change e.symm a.toMul = e.symm 1
    rw [map_one]
    apply (pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).mp
    rw [← map_pow, show a.toMul ^ p = 1 from congrArg Additive.toMul ha, map_one]

end AnabelianGeometry.WeightFiltration
