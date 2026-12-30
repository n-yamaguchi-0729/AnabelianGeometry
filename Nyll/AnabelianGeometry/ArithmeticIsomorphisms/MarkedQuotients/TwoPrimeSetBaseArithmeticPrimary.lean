/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryQuotient

/-! # The retained primary arithmetic quotient of the original base -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma sigma' : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma')

local notation "D" => π.toMonoidHom.ker
local notation "q" => arithmeticMk sigma sigma' D
local notation "ρ" => arithmeticProjection sigma sigma' π
local notation "E" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρ)

local instance mixedKernel_compact : CompactSpace E :=
  Function.Surjective.compactSpace (geometricKernelMap sigma sigma' π).continuous
    (geometricKernelMap_surjective sigma sigma' π)

omit [CompactSpace P] [TotallyDisconnectedSpace P] in
/-- The generic map of marked kernels is the native mixed geometric map on
the same original representatives. -/
theorem arithmeticPrimaryGeometricMap_eq_mixedKernelMap :
    arithmeticPrimaryGeometricMap π ρ q (arithmeticProjection_apply_mk sigma sigma' π) =
      geometricKernelMap sigma sigma' π := by
  apply ContinuousMonoidHom.ext
  intro d
  apply Subtype.ext
  rfl

include hp in
omit [CompactSpace P] in
/-- The original arithmetic mixed projection kills only elements in the
embedded primary geometric kernel at every retained prime. -/
theorem arithmeticMk_ker_le_primary : (q).toMonoidHom.ker ≤ arithmeticPrimaryKernel p D := by
  let h := mixedKernel_le_primaryKernel sigma sigma' p hp D
  intro x hx
  change ((x : P) : ArithmeticQuotient sigma sigma' D) = 1 at hx
  obtain ⟨d, hd, rfl⟩ := (QuotientGroup.eq_one_iff
    (N := arithmeticKernel sigma sigma' D) x).mp hx
  exact ⟨d, h hd, rfl⟩

/-- The primary arithmetic quotient of the base curve is retained in the
marked mixed arithmetic group. -/
def mixedBaseArithmeticPrimaryEquiv :
    ArithmeticPrimaryQuotient p D ≃ₜ* ArithmeticPrimaryQuotient p E :=
  retainedArithmeticPrimaryEquiv p π ρ q (arithmeticMk_surjective sigma sigma' D)
    (arithmeticProjection_apply_mk sigma sigma' π)
    (arithmeticMk_ker_le_primary sigma sigma' π p hp)

/-- The retained comparison on the base uses the original mixed representative. -/
theorem mixedBaseArithmeticPrimaryEquiv_apply_mk (x : P) :
    mixedBaseArithmeticPrimaryEquiv sigma sigma' π p hp (arithmeticPrimaryMk p D x) =
      arithmeticPrimaryMk p E (q x) := rfl

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
