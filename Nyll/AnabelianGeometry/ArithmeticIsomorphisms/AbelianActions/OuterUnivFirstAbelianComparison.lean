/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.OuterUnivMixedComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedFullAbelianization
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.SigmaCoverImages
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.ArithmeticFirstAbelianization
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The first geometric abelian quotient and original full arithmetic abelianization

The first quotient used below is literally the existing `ArithmeticFirstQuotient` of the
kernel of the original marking. Its abbreviation is `TwoPrimeSet.ArithmeticAbelianQuotient`;
no new quotient type is introduced.

The comparison is the composition of the existing intrinsic-first equivalence and
first-quotient congruence. It identifies the two-prime-set quotient representatives with the
original first quotient and then with the original full arithmetic abelianization. The
marked comparison is the already constructed canonical `firstEquivOfMarked` and
`originalAbelianEquivOfMarked` of the same mixed map.
-/

@[expose] public section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

/-- The outer-unrestricted comparison sends the existing mixed geometric image back to the
literal kernel of the arithmetic marking. -/
theorem geometricImage_map_outerUnivArithmeticEquiv_symm :
    (MixedAbelianProSigma.geometricImage sigma π.toMonoidHom.ker).map
        (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker).symm.toMulEquiv.toMonoidHom =
      (arithmeticProjection sigma Set.univ π).toMonoidHom.ker := by
  have hcomp :
      (MixedAbelianProSigma.arithmeticProjection sigma π).toMonoidHom.comp
          (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker).toMulEquiv.toMonoidHom =
        (arithmeticProjection sigma Set.univ π).toMonoidHom := by
    apply MonoidHom.ext
    intro g
    exact outerUnivArithmeticEquiv_over_base sigma π g
  have hgeom : MixedAbelianProSigma.geometricImage sigma π.toMonoidHom.ker =
      (MixedAbelianProSigma.arithmeticProjection sigma π).toMonoidHom.ker :=
    (MixedAbelianProSigma.arithmeticProjection_ker sigma π).symm
  rw [hgeom]
  exact (MonoidHom.ker_comp_mulEquiv
    (MixedAbelianProSigma.arithmeticProjection sigma π).toMonoidHom
    (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker).toMulEquiv).symm.trans
      (congrArg MonoidHom.ker hcomp)

variable [CompactSpace P]

/-- The original first quotient identifies with the first quotient of the two-prime-set
arithmetic group. -/
noncomputable def outerUnivFirstEquiv :
    ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (arithmeticProjection sigma Set.univ π).toMonoidHom.ker :=
  (MixedAbelianProSigma.firstIntrinsicEquiv π.toMonoidHom.ker sigma).trans
    (arithmeticFirstCongr (MixedAbelianProSigma.geometricImage sigma π.toMonoidHom.ker)
      (arithmeticProjection sigma Set.univ π).toMonoidHom.ker
      (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker).symm
      (geometricImage_map_outerUnivArithmeticEquiv_symm sigma π))

/-- The first comparison retains the original arithmetic representative through both quotients. -/
@[simp] theorem outerUnivFirstEquiv_apply_mk (g : P) :
    outerUnivFirstEquiv sigma π (arithmeticFirstMk π.toMonoidHom.ker g) =
      arithmeticFirstMk (arithmeticProjection sigma Set.univ π).toMonoidHom.ker
        (arithmeticMk sigma Set.univ π.toMonoidHom.ker g) := by
  simp only [outerUnivFirstEquiv, ContinuousMulEquiv.trans_apply,
    MixedAbelianProSigma.firstIntrinsicEquiv_apply_mk, arithmeticFirstCongr_apply_mk,
    outerUnivArithmeticEquiv_symm_apply_mk]

/-- The first comparison agrees with the existing mixed-to-first projection on every class. -/
theorem outerUnivFirstEquiv_firstProjection
    (g : ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker) :
    outerUnivFirstEquiv sigma π
        (MixedAbelianProSigma.firstProjection π.toMonoidHom.ker sigma
          (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker g)) =
      arithmeticFirstMk (arithmeticProjection sigma Set.univ π).toMonoidHom.ker g := by
  obtain ⟨x, rfl⟩ := arithmeticMk_surjective sigma Set.univ π.toMonoidHom.ker g
  rw [outerUnivArithmeticEquiv_apply_mk, MixedAbelianProSigma.firstProjection_apply_mk,
    outerUnivFirstEquiv_apply_mk]

/-- Both first quotients retain the same original arithmetic marking. -/
theorem outerUnivFirstEquiv_over_base (g : ArithmeticFirstQuotient π.toMonoidHom.ker) :
    arithmeticFirstProjection (arithmeticProjection sigma Set.univ π)
        (outerUnivFirstEquiv sigma π g) = arithmeticFirstProjection π g := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) g
  change arithmeticFirstProjection (arithmeticProjection sigma Set.univ π)
      (outerUnivFirstEquiv sigma π (arithmeticFirstMk π.toMonoidHom.ker x)) =
    arithmeticFirstProjection π (arithmeticFirstMk π.toMonoidHom.ker x)
  rw [outerUnivFirstEquiv_apply_mk]
  rfl

/-- The canonical projection from the first two-prime-set quotient to the original full
arithmetic abelianization. -/
noncomputable def outerUnivFirstToOriginalAbelianization :
    ArithmeticFirstQuotient (arithmeticProjection sigma Set.univ π).toMonoidHom.ker →ₜ*
      TopologicalAbelianization P :=
  (arithmeticFirstToAbelianization π.toMonoidHom.ker).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (outerUnivFirstEquiv sigma π).symm)

/-- On a mixed representative, the full-abelian projection uses the existing original first map. -/
theorem outerUnivFirstToOriginalAbelianization_firstMk
    (g : ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker) :
    outerUnivFirstToOriginalAbelianization sigma π
        (arithmeticFirstMk (arithmeticProjection sigma Set.univ π).toMonoidHom.ker g) =
      arithmeticFirstToAbelianization π.toMonoidHom.ker
        (MixedAbelianProSigma.firstProjection π.toMonoidHom.ker sigma
          (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker g)) := by
  change arithmeticFirstToAbelianization π.toMonoidHom.ker
      ((outerUnivFirstEquiv sigma π).symm
        (arithmeticFirstMk (arithmeticProjection sigma Set.univ π).toMonoidHom.ker g)) = _
  rw [← outerUnivFirstEquiv_firstProjection sigma π g,
    ContinuousMulEquiv.symm_apply_apply]

/-- The projected original representative is its class in the original full abelianization. -/
@[simp] theorem outerUnivFirstToOriginalAbelianization_apply_mk (g : P) :
    outerUnivFirstToOriginalAbelianization sigma π
        (arithmeticFirstMk (arithmeticProjection sigma Set.univ π).toMonoidHom.ker
          (arithmeticMk sigma Set.univ π.toMonoidHom.ker g)) =
      TopologicalAbelianization.mk P g := by
  rw [outerUnivFirstToOriginalAbelianization_firstMk, outerUnivArithmeticEquiv_apply_mk,
    MixedAbelianProSigma.firstProjection_apply_mk, arithmeticFirstToAbelianization_apply_mk]

section MarkedIsomorphism

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
  [T2Space P'] [TotallyDisconnectedSpace P'] [CompactSpace P']
  (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]
  (e : MixedAbelianProSigma.ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    MixedAbelianProSigma.ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (he : ∀ g, MixedAbelianProSigma.arithmeticProjection sigma π' (e g) =
    MixedAbelianProSigma.arithmeticProjection sigma π g)

/-- The canonical original first map is the same specified map on the two-prime-set quotient
representatives. -/
theorem outerUnivFirstEquiv_firstEquivOfMarked
    (g : ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker) :
    outerUnivFirstEquiv sigma π'
        (MixedAbelianProSigma.firstEquivOfMarked sigma π π' e he
          (MixedAbelianProSigma.firstProjection π.toMonoidHom.ker sigma
            (outerUnivArithmeticEquiv sigma π.toMonoidHom.ker g))) =
      arithmeticFirstMk (arithmeticProjection sigma Set.univ π').toMonoidHom.ker
        (outerUnivEquivOfMixed sigma π π' e g) := by
  rw [MixedAbelianProSigma.firstEquivOfMarked_firstProjection,
    ← outerUnivEquivOfMixed_apply sigma π π' e g]
  exact outerUnivFirstEquiv_firstProjection sigma π' _

/-- The same marked full-abelian map intertwines the first-quotient projections. -/
theorem originalAbelianEquivOfMarked_outerUnivFirstMk
    (g : ArithmeticQuotient sigma Set.univ π.toMonoidHom.ker) :
    MixedAbelianProSigma.originalAbelianEquivOfMarked sigma π π' e he
        (outerUnivFirstToOriginalAbelianization sigma π
          (arithmeticFirstMk (arithmeticProjection sigma Set.univ π).toMonoidHom.ker g)) =
      outerUnivFirstToOriginalAbelianization sigma π'
        (arithmeticFirstMk (arithmeticProjection sigma Set.univ π').toMonoidHom.ker
          (outerUnivEquivOfMixed sigma π π' e g)) := by
  rw [outerUnivFirstToOriginalAbelianization_firstMk,
    outerUnivFirstToOriginalAbelianization_firstMk,
    MixedAbelianProSigma.originalAbelianEquivOfMarked_toAbelianization,
    MixedAbelianProSigma.firstEquivOfMarked_firstProjection,
    outerUnivEquivOfMixed_apply]

end MarkedIsomorphism

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
