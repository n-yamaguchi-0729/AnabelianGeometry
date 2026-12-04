module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveProPRank

/-!
# The p-adic rank of the original tame curve group

The original tame restriction is p-adically linear and bijective on actual abelian pro-p
quotients. This transfers the geometric rank without a full-etale lift of an arithmetic
mixed isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

universe u

/-- The original tame comparison is linear for the canonical continuous-power actions. -/
def tameAbelianProPLinearEquiv
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    Additive (AbelianProPQuotient p (π₁ᵉᵗ(x))) ≃ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p (π₁ᵗ(c, j, x))) :=
  LinearEquiv.ofBijective
    (AbelianProPQuotient.mapLinear p (π₁ᵉᵗ(x)) (tameProjection c j x))
    (tameAbelianProPEquivOfIsUnit c j p hp x).bijective

end EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The tame abelian pro-p group has rank 2g + max(r−1,0), in every characteristic with p
invertible. -/
theorem finrank_tameAbelianProP_curve
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    Module.finrank ℤ_[p]
      (Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi)))) =
        2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1) :=
  (EtaleFundamentalGroups.Tame.tameAbelianProPLinearEquiv M.toBase j p hp xi).finrank_eq.symm.trans
    (finrank_abelianProP_curve M j p hp xi)

end AnabelianGeometry.GeometricFundamentalGroup
