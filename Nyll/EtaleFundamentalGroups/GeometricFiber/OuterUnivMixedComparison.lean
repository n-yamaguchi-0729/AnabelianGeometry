/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic
public import Nyll.ProCGroups.FiniteGroups.TwoPrimeSetFormation
public import Nyll.ProCGroups.FiniteGroups.AbelianSigmaByAbelian
public import Nyll.ProCGroups.Abelian.SigmaFormationQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualMonotonicity
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# The outer-unrestricted two-prime-set quotient and the original mixed quotient

The original two-prime-set quotient with outer prime set `Set.univ` kills exactly the
existing mixed kernel. The resulting comparison retains every original arithmetic
representative and its original arithmetic marking. Consequently a marked isomorphism of the
original mixed quotients supplies the marking on the corresponding two-prime-set quotients.
-/

@[expose] public section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass

universe u v

variable (sigma : Set ℕ)

section Geometric

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- An unrestricted outer prime set leaves the original mixed residual kernel. -/
theorem kernel_outer_univ_eq_mixed :
    kernel sigma Set.univ G = MixedAbelianProSigma.kernel sigma G := by
  calc
    kernel sigma Set.univ G =
        proCResidualCore (abelianSigmaByAbelian sigma) G := by
      apply le_antisymm
      · apply proCResidualCore_antitone
        intro Q _ hQ
        refine ⟨hQ, ?_⟩
        exact ⟨hQ.1, fun p _ hp => (hp (Set.mem_univ p)).elim⟩
      · exact proCResidualCore_antitone (fun hQ => hQ.1)
    _ = MixedAbelianProSigma.kernel sigma G :=
      MixedAbelianProSigma.residualCore_eq_kernel sigma

end Geometric

section Arithmetic

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [TotallyDisconnectedSpace P]
  (D : Subgroup P) [CompactSpace D]

/-- The two descriptions kill the same subgroup inside the original arithmetic group. -/
theorem arithmeticKernel_outer_univ_eq_mixed :
    arithmeticKernel sigma Set.univ D = MixedAbelianProSigma.arithmeticKernel sigma D :=
  congrArg (fun H : Subgroup D => H.map D.subtype) (kernel_outer_univ_eq_mixed sigma)

variable [D.Normal]

/-- The original outer-unrestricted formation quotient is the existing mixed quotient. -/
noncomputable def outerUnivArithmeticEquiv :
    ArithmeticQuotient sigma Set.univ D ≃ₜ* MixedAbelianProSigma.ArithmeticQuotient sigma D :=
  QuotientGroup.congrₜ _ _ (ContinuousMulEquiv.refl P) (by
    change (arithmeticKernel sigma Set.univ D).map (MonoidHom.id P) = _
    rw [Subgroup.map_id, arithmeticKernel_outer_univ_eq_mixed])

/-- The comparison keeps the original arithmetic representative. -/
@[simp] theorem outerUnivArithmeticEquiv_apply_mk (g : P) :
    outerUnivArithmeticEquiv sigma D (arithmeticMk sigma Set.univ D g) =
      MixedAbelianProSigma.arithmeticMk sigma D g := rfl

/-- The inverse comparison keeps the same original arithmetic representative. -/
@[simp] theorem outerUnivArithmeticEquiv_symm_apply_mk (g : P) :
    (outerUnivArithmeticEquiv sigma D).symm (MixedAbelianProSigma.arithmeticMk sigma D g) =
      arithmeticMk sigma Set.univ D g := by
  apply (outerUnivArithmeticEquiv sigma D).injective
  rw [ContinuousMulEquiv.apply_symm_apply, outerUnivArithmeticEquiv_apply_mk]

end Arithmetic

section Marked

variable {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

/-- The comparison preserves the actual arithmetic marking, without changing its base group. -/
theorem outerUnivArithmeticEquiv_over_base
    (g : ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker) :
    MixedAbelianProSigma.arithmeticProjection sigma π
        (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker g) =
      arithmeticProjection sigma Set.univ π g := by
  obtain ⟨x, rfl⟩ := arithmeticMk_surjective sigma Set.univ π.toMonoidHom.ker g
  rfl

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [TotallyDisconnectedSpace P']
  (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]
  (e : MixedAbelianProSigma.ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    MixedAbelianProSigma.ArithmeticQuotient sigma π'.toMonoidHom.ker)

/-- The specified mixed isomorphism on the original two-prime-set quotients. -/
noncomputable def outerUnivEquivOfMixed :
    ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma Set.univ π'.toMonoidHom.ker :=
  (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker).trans
    (e.trans (outerUnivArithmeticEquiv sigma π'.toMonoidHom.ker).symm)

/-- The transported isomorphism is the specified original mixed map under the comparisons. -/
theorem outerUnivEquivOfMixed_apply
    (g : ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker) :
    outerUnivArithmeticEquiv sigma π'.toMonoidHom.ker
        (outerUnivEquivOfMixed sigma π π' e g) =
      e (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker g) :=
  (outerUnivArithmeticEquiv sigma π'.toMonoidHom.ker).apply_symm_apply _

/-- The original marked-isomorphism hypothesis supplies the marking on the two-prime-set
quotient. -/
theorem outerUnivEquivOfMixed_over_base
    (he : ∀ g, MixedAbelianProSigma.arithmeticProjection sigma π' (e g) =
      MixedAbelianProSigma.arithmeticProjection sigma π g)
    (g : ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker) :
    arithmeticProjection sigma Set.univ π' (outerUnivEquivOfMixed sigma π π' e g) =
      arithmeticProjection sigma Set.univ π g := by
  calc
    arithmeticProjection sigma Set.univ π' (outerUnivEquivOfMixed sigma π π' e g) =
        MixedAbelianProSigma.arithmeticProjection sigma π'
          (outerUnivArithmeticEquiv sigma π'.toMonoidHom.ker
            (outerUnivEquivOfMixed sigma π π' e g)) :=
      (outerUnivArithmeticEquiv_over_base sigma π' _).symm
    _ = MixedAbelianProSigma.arithmeticProjection sigma π'
        (e (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker g)) :=
      congrArg (MixedAbelianProSigma.arithmeticProjection sigma π')
        (outerUnivEquivOfMixed_apply sigma π π' e g)
    _ = MixedAbelianProSigma.arithmeticProjection sigma π
        (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker g) := he _
    _ = arithmeticProjection sigma Set.univ π g :=
      outerUnivArithmeticEquiv_over_base sigma π g

end Marked

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
