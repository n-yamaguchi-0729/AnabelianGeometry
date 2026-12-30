/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenCoverArithmeticPrimary

/-! # Cover-to-base squares for the retained arithmetic primary quotients -/

public section

namespace ProCGroups.Abelian

universe u v

variable {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T1Space Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) (q : P →ₜ* Q) (hq : ∀ x, ρ (q x) = π x)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker]
  (W : OpenSubgroup Q) (p : ℕ) [Fact p.Prime]

local notation "C" => OpenSubgroup.toSubgroup W
local notation "B" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom q) C
local notation "i" => ContinuousMonoidHom.subtype B
local notation "j" => ContinuousMonoidHom.subtype C
local notation "πB" => ContinuousMonoidHom.comp π i
local notation "ρC" => ContinuousMonoidHom.comp ρ j
local notation "f" => ContinuousMonoidHom.restrictPreimage q C
local notation "H" => OpenSubgroup.comap (Subgroup.subtype ρ.toMonoidHom.ker)
  continuous_subtypeVal W
local notation "h" => arithmeticPrimaryGeometricMap π ρ q hq
local notation "V" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom h)
  (OpenSubgroup.toSubgroup H)

local instance sourceCover_compact : CompactSpace B :=
  (W.isClosed.preimage q.continuous).isClosedEmbedding_subtypeVal.compactSpace

local instance targetCover_compact : CompactSpace C :=
  W.isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance sourceCoverKernel_compact : CompactSpace (πB).toMonoidHom.ker :=
  ContinuousMonoidHom.compactSpace_ker πB

local instance targetCoverKernel_compact : CompactSpace (ρC).toMonoidHom.ker :=
  ContinuousMonoidHom.compactSpace_ker ρC

local instance coverToBaseGeometricPreimage_compact : CompactSpace V :=
  ((H).isClosed.preimage (h).continuous).isClosedEmbedding_subtypeVal.compactSpace

/-- Restricting a marked quotient to an actual cover commutes with both
cover-to-base maps on arithmetic primary quotients. -/
theorem preimageCoverArithmeticPrimaryEquiv_coverToBase
    (hq' : Function.Surjective q)
    (hker : q.toMonoidHom.ker ≤ arithmeticPrimaryKernel p π.toMonoidHom.ker)
    (hinj : Function.Injective (AbelianProPQuotient.map p
      (ContinuousMonoidHom.restrictPreimage h (H).toSubgroup))) :
    (ContinuousMonoidHom.ofClass
        (retainedArithmeticPrimaryEquiv p π ρ q hq' hq hker)).comp
      (arithmeticPrimaryMap p πB π i (fun _ => rfl)) =
    (arithmeticPrimaryMap p ρC ρ j (fun _ => rfl)).comp
      (ContinuousMonoidHom.ofClass
        (preimageCoverArithmeticPrimaryEquiv π ρ q hq W p hq' hinj)) := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticPrimaryKernel p (πB).toMonoidHom.ker) x
  let A := retainedArithmeticPrimaryEquiv p π ρ q hq' hq hker
  let F := preimageCoverArithmeticPrimaryEquiv π ρ q hq W p hq' hinj
  change A (arithmeticPrimaryMap p πB π i (fun _ => rfl)
      (arithmeticPrimaryMk p (πB).toMonoidHom.ker z)) =
    arithmeticPrimaryMap p ρC ρ j (fun _ => rfl)
      (F (arithmeticPrimaryMk p (πB).toMonoidHom.ker z))
  rfl

end ProCGroups.Abelian
