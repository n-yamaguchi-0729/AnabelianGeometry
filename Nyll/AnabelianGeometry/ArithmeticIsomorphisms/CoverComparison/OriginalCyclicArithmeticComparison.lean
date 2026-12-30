/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ArithmeticProPRetainedCyclicCover

/-!
# The prescribed arithmetic isomorphism on original cyclic cover quotients

The original full arithmetic groups need not be isomorphic. The given marked pro-p
metabelian isomorphism and its original finite-character compatibility already induce an
isomorphism of the original covers' geometrically abelian pro-p arithmetic quotients. It
retains the original base and representative comparison, as required for the Kummer step of
the genus-zero theorem.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.ProC

open Abelian Abelian.MixedAbelianProSigma

local instance compactOriginalCyclicKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

local instance compactOriginalCyclicOpen
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (H : OpenSubgroup P) : CompactSpace (H : Subgroup P) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

variable (p : ℕ) [Fact p.Prime]
    {P Q Γ C E : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [CommGroup E] [TopologicalSpace E] [DiscreteTopology E]
    (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
    (χ : ArithmeticProPMetabelianQuotient p πP →ₜ* C)
    (ψ : ArithmeticProPMetabelianQuotient p πQ →ₜ* E)
    (Φ : ArithmeticProPMetabelianQuotient p πP ≃ₜ* ArithmeticProPMetabelianQuotient p πQ)
    (a : C ≃* E) (hχ : ∀ x, ψ (Φ x) = a (χ x))
    (hΦ : ∀ x, arithmeticProPMetabelianProjection p πQ (Φ x) =
      arithmeticProPMetabelianProjection p πP x)

/-- The original cyclic covers' first geometric pro-p arithmetic quotients
are determined by the specified base metabelian isomorphism. -/
def originalCyclicArithmeticComparison :
    ArithmeticFirstQuotient (arithmeticProPProjection p
        (originalProPMetabelianCyclicBase p πP χ)).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (arithmeticProPProjection p
        (originalProPMetabelianCyclicBase p πQ ψ)).toMonoidHom.ker :=
  (originalProPMetabelianCyclicAbelianEquiv p πP χ).trans
    ((cyclicCharacterCoverFirstEquiv (arithmeticProPMetabelianProjection p πP)
      (arithmeticProPMetabelianProjection p πQ) χ ψ Φ a hχ hΦ).trans
        (originalProPMetabelianCyclicAbelianEquiv p πQ ψ).symm)

/-- The induced cover comparison preserves the original marked arithmetic projection. -/
theorem originalCyclicArithmeticComparison_over_base
    (x : ArithmeticFirstQuotient (arithmeticProPProjection p
      (originalProPMetabelianCyclicBase p πP χ)).toMonoidHom.ker) :
    arithmeticFirstProjection (arithmeticProPProjection p
        (originalProPMetabelianCyclicBase p πQ ψ))
          (originalCyclicArithmeticComparison p πP πQ χ ψ Φ a hχ hΦ x) =
      arithmeticFirstProjection (arithmeticProPProjection p
        (originalProPMetabelianCyclicBase p πP χ)) x := by
  let eP := originalProPMetabelianCyclicAbelianEquiv p πP χ
  let eQ := originalProPMetabelianCyclicAbelianEquiv p πQ ψ
  let eH := cyclicCharacterCoverFirstEquiv (arithmeticProPMetabelianProjection p πP)
    (arithmeticProPMetabelianProjection p πQ) χ ψ Φ a hχ hΦ
  have hmiddle (z) :
      arithmeticFirstProjection (retainedArithmeticCoverBase
          (arithmeticProPProjection p πQ) (cyclicCharacterKernel ψ)) (eH z) =
        arithmeticFirstProjection (retainedArithmeticCoverBase
          (arithmeticProPProjection p πP) (cyclicCharacterKernel χ)) z := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective
      (arithmeticFirstKernel (retainedArithmeticCoverBase
        (arithmeticProPProjection p πP) (cyclicCharacterKernel χ)).toMonoidHom.ker) z
    exact hΦ t.val
  have hQ := originalProPMetabelianCyclicAbelianEquiv_over_base p πQ ψ
    (eQ.symm (eH (eP x)))
  have hP := originalProPMetabelianCyclicAbelianEquiv_over_base p πP χ x
  change arithmeticFirstProjection (arithmeticProPProjection p
    (originalProPMetabelianCyclicBase p πQ ψ)) (eQ.symm (eH (eP x))) = _
  exact hQ.symm.trans ((congrArg (arithmeticFirstProjection
    (retainedArithmeticCoverBase (arithmeticProPProjection p πQ) (cyclicCharacterKernel ψ)))
      (eQ.apply_symm_apply (eH (eP x)))).trans ((hmiddle (eP x)).trans hP))

end ProCGroups.ProC
