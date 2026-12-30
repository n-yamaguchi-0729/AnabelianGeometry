/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveProPMetabelianCenter
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction

/-!
# The original geometric curve group inside its arithmetic metabelian quotient

The actual arithmetic exact sequence identifies the geometric fundamental group with the
original kernel. Residual pro-p reduction and metabelianization transport that equivalence
to the kernel of the actual retained Galois projection. Thus the proved curve center theorem
applies directly to that arithmetic kernel.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve SchemeTheory
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.GeometricFundamentalGroup

local instance compactArithmeticCurveKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (p : ℕ) [Fact p.Prime]

/-- The actual geometric pro-p metabelian curve group is precisely the kernel
of the original arithmetic pro-p metabelian Galois projection. -/
noncomputable def geometricProPMetabelianKernelEquiv :
    MaxSolvQuot (Aut (fiber xi) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2 ≃ₜ*
        (arithmeticProPMetabelianProjection p
          (arithmeticFundamentalGroupHom k κ f
            (xi ≫ Limits.pullback.snd (specMap k κ) f))).toMonoidHom.ker :=
  (solvableQuotientContinuousMulEquiv
    (residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
      (geometricFundamentalGroupKernelEquiv k κ X f xi)) 2).trans
    (arithmeticProPMetabelianGeometricEquiv p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f)))

/-- On representatives the kernel equivalence is the original geometric map,
followed by the two actual arithmetic quotient maps. -/
theorem geometricProPMetabelianKernelEquiv_apply_mk (g : Aut (fiber xi)) :
    let q := arithmeticFundamentalGroupHom k κ f
      (xi ≫ Limits.pullback.snd (specMap k κ) f)
    ((geometricProPMetabelianKernelEquiv k κ X f xi p
      (toMaxSolvQuot _ 2 (QuotientGroup.mk'
        (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) g))) :
      ArithmeticProPMetabelianQuotient p q) =
        arithmeticMetabelianMk (arithmeticProPProjection p q).toMonoidHom.ker
          (arithmeticProPMk p q.toMonoidHom.ker
            (fundamentalGroupHom (Limits.pullback.snd (specMap k κ) f) xi g)) := by
  intro q
  rfl

/-- The actual geometric kernel of a hyperbolic curve's arithmetic pro-p
metabelian quotient has trivial center, with no center or free-basis premise. -/
theorem center_eq_bot_arithmeticProPMetabelianKernel
    [CharZero κ] [IsAlgClosed κ]
    {F : Type} [Field F] [Algebra κ F] (M : CurveModel κ F)
    [IsIntegral (Limits.pullback (specMap k κ) f : Scheme)]
    [IsNormalIntegral (Limits.pullback (specMap k κ) f : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (specMap k κ) f : Scheme)]
    [CompactSpace (Limits.pullback (specMap k κ) f : Scheme)]
    (j : Limits.pullback (specMap k κ) f ⟶ M.C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hr : 2 ≤ 2 * genusFF κ F + (Nat.card (M.openBoundaryPlaces j) - 1)) :
    Subgroup.center
      (arithmeticProPMetabelianProjection p
        (arithmeticFundamentalGroupHom k κ f
          (xi ≫ Limits.pullback.snd (specMap k κ) f))).toMonoidHom.ker = ⊥ := by
  let e := geometricProPMetabelianKernelEquiv k κ X f xi p
  rw [← Subgroup.map_center_eq e.toMulEquiv,
    center_eq_bot_curve_proPMetabelian M j hboundary hr xi p, Subgroup.map_bot]

end AnabelianGeometry.GeometricFundamentalGroup
