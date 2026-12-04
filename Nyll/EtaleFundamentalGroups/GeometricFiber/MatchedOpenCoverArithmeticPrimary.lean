/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenCoverArithmeticPrimary
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotientTransport

/-! # Marked arithmetic primary isomorphisms of corresponding open covers -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian

universe u v

variable {P Q : Type u} [Group P] [TopologicalSpace P]
  [Group Q] [TopologicalSpace Q] (e : P ≃ₜ* Q) (W : OpenSubgroup P)

/-- The image of an open cover group by its specified arithmetic comparison. -/
def markedOpenCoverImage : OpenSubgroup Q :=
  ⟨W.toSubgroup.map e.toMonoidHom, e.toHomeomorph.isOpenMap (W : Set P) W.isOpen⟩

/-- The marked group isomorphism restricts to the open cover and its image. -/
def markedOpenCoverEquiv : W.toSubgroup ≃ₜ* (markedOpenCoverImage e W).toSubgroup :=
  ProC.subgroupMapContinuousMulEquiv e W.toSubgroup

/-- Open-subgroup transport preserves the ordering of nested covers. -/
theorem markedOpenCoverImage_mono {U : OpenSubgroup P} (hWU : W ≤ U) :
    markedOpenCoverImage e W ≤ markedOpenCoverImage e U :=
  Subgroup.map_mono hWU

variable [IsTopologicalGroup P] [IsTopologicalGroup Q]
  [CompactSpace P] [CompactSpace Q] [T2Space P] [T2Space Q] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T1Space Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) (he : ∀ x, ρ (e x) = π x)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker] (p : ℕ) [Fact p.Prime]

local notation "V" => markedOpenCoverImage e W
local notation "i" => ContinuousMonoidHom.subtype (OpenSubgroup.toSubgroup W)
local notation "j" => ContinuousMonoidHom.subtype (OpenSubgroup.toSubgroup V)
local notation "πW" => ContinuousMonoidHom.comp π i
local notation "ρV" => ContinuousMonoidHom.comp ρ j

local instance openCover_compact : CompactSpace W.toSubgroup :=
  W.isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance openCoverImage_compact : CompactSpace (V).toSubgroup :=
  (V).isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance openCoverKernel_compact : CompactSpace (πW).toMonoidHom.ker :=
  ContinuousMonoidHom.compactSpace_ker πW

local instance openCoverImageKernel_compact : CompactSpace (ρV).toMonoidHom.ker :=
  ContinuousMonoidHom.compactSpace_ker ρV

/-- The restriction of the marked mixed isomorphism induces an actual
arithmetic primary isomorphism between the two mixed open subgroups. -/
def arithmeticPrimaryCongrOfMarkedOpenCover :
    ArithmeticPrimaryQuotient p (πW).toMonoidHom.ker ≃ₜ*
      ArithmeticPrimaryQuotient p (ρV).toMonoidHom.ker :=
  arithmeticPrimaryCongr p πW ρV (markedOpenCoverEquiv e W) (fun x => he x.val)

omit [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker] in
/-- Each marked restriction evaluates on the actual corresponding open
subgroup representative. -/
theorem arithmeticPrimaryCongrOfMarkedOpenCover_apply_mk (x : W.toSubgroup) :
    arithmeticPrimaryCongrOfMarkedOpenCover e W π ρ he p
        (arithmeticPrimaryMk p (πW).toMonoidHom.ker x) =
      arithmeticPrimaryMk p (ρV).toMonoidHom.ker (markedOpenCoverEquiv e W x) := rfl

/-- The marked open-cover isomorphism and base isomorphism commute with
the inclusions on the arithmetic primary quotients. -/
theorem arithmeticPrimaryCongrOfMarkedOpenCover_coverToBase :
    (ContinuousMonoidHom.toContinuousMonoidHom (arithmeticPrimaryCongr p π ρ e he)).comp
      (arithmeticPrimaryMap p πW π i (fun _ => rfl)) =
    (arithmeticPrimaryMap p ρV ρ j (fun _ => rfl)).comp
      (ContinuousMonoidHom.toContinuousMonoidHom
        (arithmeticPrimaryCongrOfMarkedOpenCover e W π ρ he p)) := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticPrimaryKernel p (πW).toMonoidHom.ker) x
  change arithmeticPrimaryCongr p π ρ e he
      (arithmeticPrimaryMap p πW π i (fun _ => rfl)
        (arithmeticPrimaryMk p (πW).toMonoidHom.ker z)) =
    arithmeticPrimaryMap p ρV ρ j (fun _ => rfl)
      (arithmeticPrimaryCongrOfMarkedOpenCover e W π ρ he p
        (arithmeticPrimaryMk p (πW).toMonoidHom.ker z))
  rfl

omit [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker] in
/-- Marked isomorphisms on nested open subgroups commute with their
inclusions on the arithmetic primary quotients. -/
theorem arithmeticPrimaryCongrOfMarkedOpenCover_inclusion (U : OpenSubgroup P) (hWU : W ≤ U) :
    (ContinuousMonoidHom.toContinuousMonoidHom
      (arithmeticPrimaryCongrOfMarkedOpenCover e U π ρ he p)).comp
      (arithmeticPrimaryOpenImageInclusion π W p U hWU) =
    (arithmeticPrimaryOpenImageInclusion ρ V p (markedOpenCoverImage e U)
        (markedOpenCoverImage_mono e W hWU)).comp
      (ContinuousMonoidHom.toContinuousMonoidHom
        (arithmeticPrimaryCongrOfMarkedOpenCover e W π ρ he p)) := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticPrimaryKernel p (πW).toMonoidHom.ker) x
  rfl

end ProCGroups.Abelian
