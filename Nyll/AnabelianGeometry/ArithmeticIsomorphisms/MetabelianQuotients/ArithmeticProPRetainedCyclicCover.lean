/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.ProC.ArithmeticProPCoverRestriction
public import Nyll.ProCGroups.Abelian.ArithmeticRetainedCyclicCover

/-!
# Original cyclic arithmetic covers retained by the pro-p metabelian group

Both quotient stages are compared with the original cover. First, the geometric pro-p
quotient of its full arithmetic preimage is recovered. Then the geometric abelianization of
that cover is recovered inside the base metabelian quotient. Thus the coefficients and
arithmetic sections used in Kummer comparison come from the original covering group, with
the same marked arithmetic projection.
-/

@[expose] public section
noncomputable section

namespace ProCGroups.ProC

open Abelian Abelian.MixedAbelianProSigma

universe u v w

local instance compactRetainedCyclicKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

local instance compactRetainedCyclicOpen
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (H : OpenSubgroup P) : CompactSpace (H : Subgroup P) :=
  H.isClosed.isClosedEmbedding_subtypeVal.compactSpace

variable (p : ℕ) [Fact p.Prime]
    {P : Type u} {Γ : Type v} {C : Type w}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (π : P →ₜ* Γ) (χ : ArithmeticProPMetabelianQuotient p π →ₜ* C)

/-- The original full arithmetic preimage of the specified cyclic character cover. -/
def originalProPMetabelianCyclicCover : OpenSubgroup P :=
  arithmeticProPCoverPreimage p π
    (arithmeticMetabelianCoverPreimage (arithmeticProPProjection p π) (cyclicCharacterKernel χ))

/-- The arithmetic projection of the original full cyclic covering group. -/
def originalProPMetabelianCyclicBase :
    (originalProPMetabelianCyclicCover p π χ : Subgroup P) →ₜ* Γ :=
  arithmeticProPCoverBase p π
    (arithmeticMetabelianCoverPreimage (arithmeticProPProjection p π) (cyclicCharacterKernel χ))

/-- The original cover's geometrically abelian pro-p arithmetic quotient is
canonically the first geometric quotient of the retained cyclic subgroup. -/
def originalProPMetabelianCyclicAbelianEquiv :
    ArithmeticFirstQuotient (arithmeticProPProjection p
        (originalProPMetabelianCyclicBase p π χ)).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (retainedArithmeticCoverBase
        (arithmeticProPProjection p π) (cyclicCharacterKernel χ)).toMonoidHom.ker := by
  let H := arithmeticMetabelianCoverPreimage
    (arithmeticProPProjection p π) (cyclicCharacterKernel χ)
  let π₀ := originalProPMetabelianCyclicBase p π χ
  let πH := arithmeticMetabelianCoverBase
    (arithmeticProPProjection p π) (cyclicCharacterKernel χ)
  let e := arithmeticProPCoverEquiv p π H
  have he : ∀ x, πH (e x) = arithmeticProPProjection p π₀ x :=
    arithmeticProPCoverEquiv_over_base p π H
  let e₁ := arithmeticFirstCongr (arithmeticProPProjection p π₀).toMonoidHom.ker
    πH.toMonoidHom.ker e
      (retainedArithmetic_map_kernel (arithmeticProPProjection p π₀) πH
        (ContinuousMonoidHom.ofClass e) e.surjective he)
  exact e₁.trans (retainedCyclicArithmeticAbelianCoverEquiv (arithmeticProPProjection p π) χ)

/-- The arithmetic cover comparison keeps the original representative through
both geometric quotient stages. -/
theorem originalProPMetabelianCyclicAbelianEquiv_apply_mk
    (x : (originalProPMetabelianCyclicCover p π χ : Subgroup P)) :
    originalProPMetabelianCyclicAbelianEquiv p π χ
        (arithmeticFirstMk (arithmeticProPProjection p
          (originalProPMetabelianCyclicBase p π χ)).toMonoidHom.ker
            (arithmeticProPMk p (originalProPMetabelianCyclicBase p π χ).toMonoidHom.ker x)) =
      arithmeticFirstMk (retainedArithmeticCoverBase
          (arithmeticProPProjection p π) (cyclicCharacterKernel χ)).toMonoidHom.ker
        (arithmeticMetabelianCoverMap (arithmeticProPProjection p π) (cyclicCharacterKernel χ)
          (arithmeticProPCoverMap p π
            (arithmeticMetabelianCoverPreimage (arithmeticProPProjection p π)
              (cyclicCharacterKernel χ)) x)) := rfl

/-- No arithmetic labels change when extracting the original cover quotient. -/
theorem originalProPMetabelianCyclicAbelianEquiv_over_base
    (x : ArithmeticFirstQuotient (arithmeticProPProjection p
      (originalProPMetabelianCyclicBase p π χ)).toMonoidHom.ker) :
    arithmeticFirstProjection (retainedArithmeticCoverBase
        (arithmeticProPProjection p π) (cyclicCharacterKernel χ))
          (originalProPMetabelianCyclicAbelianEquiv p π χ x) =
      arithmeticFirstProjection (arithmeticProPProjection p
        (originalProPMetabelianCyclicBase p π χ)) x := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel
    (arithmeticProPProjection p (originalProPMetabelianCyclicBase p π χ)).toMonoidHom.ker) x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticProPKernel p
    (originalProPMetabelianCyclicBase p π χ).toMonoidHom.ker) q
  rfl

end ProCGroups.ProC
