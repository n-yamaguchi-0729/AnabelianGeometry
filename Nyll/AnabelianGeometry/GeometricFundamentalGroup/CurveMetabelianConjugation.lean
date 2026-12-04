/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.CurveArithmeticMetabelianKernel
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.ActualMetabelianAbelianization
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # Actual arithmetic conjugation on the original geometric metabelian curve group

The automorphism is transported through the proved original arithmetic kernel
equivalence. Its defining formula is actual conjugation in the original retained
arithmetic quotient, so no outer action or representative compatibility is an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open SchemeTheory
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients

namespace ProCGroups.ProC

/-- The canonical map from an original profinite group to its pro-p metabelian quotient. -/
def proPMetabelianMk (p : ℕ) [Fact p.Prime]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    G →ₜ* MaxSolvQuot (G ⧸ proCResidualCore (FiniteGroupClass.pGroup p) G) 2 :=
  (continuousToMaxSolvQuot _ 2).comp
    (ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup p) G))

/-- The actual pro-p metabelian quotient has its original pro-p structure. -/
theorem proPMetabelian_hasPGroupOpenNormalBasis
    (p : ℕ) [Fact p.Prime]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    HasPGroupOpenNormalBasis p
      (MaxSolvQuot (G ⧸ proCResidualCore (FiniteGroupClass.pGroup p) G) 2) := by
  let R := proCResidualCore (FiniteGroupClass.pGroup p) G
  let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
  let : TotallyDisconnectedSpace (G ⧸ R) :=
    totallyDisconnectedSpace_quotient_closedNormal R (proCResidualCore_isClosed _ _)
  exact metabelian_hasPGroupOpenNormalBasis (G ⧸ R) p
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p))

end ProCGroups.ProC

namespace AnabelianGeometry.GeometricFundamentalGroup

local instance compactConjugationCurveKernel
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

/-- Every actual arithmetic element gives its original conjugation automorphism
on the original geometric pro-p metabelian curve group. -/
noncomputable def geometricProPMetabelianConjugation
    (γ : ArithmeticProPMetabelianQuotient p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f))) :
    MaxSolvQuot (Aut (fiber xi) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2 ≃ₜ*
    MaxSolvQuot (Aut (fiber xi) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2 :=
  let e := geometricProPMetabelianKernelEquiv k κ X f xi p
  (e.trans (ProCGroups.Subgroup.conjNormalContinuousMulEquiv _ γ)).trans e.symm

/-- Evaluation in the original arithmetic quotient is literal conjugation. -/
theorem geometricProPMetabelianConjugation_apply
    (γ : ArithmeticProPMetabelianQuotient p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f)))
    (x : MaxSolvQuot (Aut (fiber xi) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2) :
    let e := geometricProPMetabelianKernelEquiv k κ X f xi p
    ((e (geometricProPMetabelianConjugation k κ X f xi p γ x)) :
      ArithmeticProPMetabelianQuotient p
        (arithmeticFundamentalGroupHom k κ f
          (xi ≫ Limits.pullback.snd (specMap k κ) f))) =
      γ * e x * γ⁻¹ := by
  intro e
  change ((e (e.symm ((ProCGroups.Subgroup.conjNormalContinuousMulEquiv _ γ) (e x)))) :
    ArithmeticProPMetabelianQuotient p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f))) = _
  rw [e.apply_symm_apply]
  rfl

end AnabelianGeometry.GeometricFundamentalGroup
