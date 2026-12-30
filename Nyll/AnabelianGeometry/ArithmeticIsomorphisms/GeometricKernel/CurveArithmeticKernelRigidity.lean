module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.CurveArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.KernelRigidity

/-!
# Arithmetic rigidity from the actual curve kernel

The existing extension-rigidity theorem applies to the original arithmetic pro-p metabelian
quotient because its actual geometric kernel is proved center-free. This supplies the
arithmetic conclusion once geometric agreement is known; it does not assert that an
arbitrary isomorphism has already been realized geometrically.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (p : ℕ) [Fact p.Prime]

local notation "π" => ContinuousMonoidHom.toMonoidHom (arithmeticProPMetabelianProjection p
  (arithmeticFundamentalGroupHom k κ f
    (xi ≫ Limits.pullback.snd (specMap k κ) f)))

/-- Original arithmetic automorphisms are determined by their actual geometric
restrictions; the required center-freeness is derived from the curve. -/
theorem curve_arithmeticProPMetabelian_eq_of_agreeOnKernel
    [CharZero κ] [IsAlgClosed κ]
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    [IsIntegral (Limits.pullback (specMap k κ) f : Scheme)]
    [IsNormalIntegral (Limits.pullback (specMap k κ) f : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (specMap k κ) f : Scheme)]
    [CompactSpace (Limits.pullback (specMap k κ) f : Scheme)]
    (j : Limits.pullback (specMap k κ) f ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hr : 2 ≤ 2 * genusFF κ F + (Nat.card (M.openBoundaryPlaces j) - 1))
    (e₁ e₂ : OverQuotientEquiv π π)
    (h : ∀ n : (π).ker, e₁.val n = e₂.val n) : e₁ = e₂ :=
  eq_of_agreeOnKernel e₁ e₂
    (GeometricFundamentalGroup.center_eq_bot_arithmeticProPMetabelianKernel
      k κ X f xi p M j hboundary hr) h

/-- Geometric inner agreement extends to the whole original arithmetic
quotient, using the same element of its geometric kernel. -/
theorem curve_arithmeticProPMetabelian_inner_of_kernel_conjugate
    [CharZero κ] [IsAlgClosed κ]
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    [IsIntegral (Limits.pullback (specMap k κ) f : Scheme)]
    [IsNormalIntegral (Limits.pullback (specMap k κ) f : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (specMap k κ) f : Scheme)]
    [CompactSpace (Limits.pullback (specMap k κ) f : Scheme)]
    (j : Limits.pullback (specMap k κ) f ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hr : 2 ≤ 2 * genusFF κ F + (Nat.card (M.openBoundaryPlaces j) - 1))
    (e₁ e₂ : OverQuotientEquiv π π) (c : (π).ker)
    (h : ∀ n : (π).ker, e₂.val n = c.val * e₁.val n * c.val⁻¹) :
    GeometricInnerRelated e₁ e₂ :=
  geometricInnerRelated_of_kernel_conjugate e₁ e₂
    (GeometricFundamentalGroup.center_eq_bot_arithmeticProPMetabelianKernel
      k κ X f xi p M j hboundary hr) c.val c.property h

end AnabelianGeometry.ArithmeticIsomorphisms
