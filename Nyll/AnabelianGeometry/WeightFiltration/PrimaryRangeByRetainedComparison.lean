module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-! # The original primary ranges in the retained geometric kernels -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

section One

variable {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (E : MaxSolvQuot G 2 ≃ₜ* P)

/-- The exact identification of the original primary quotient with the
abelianization of the retained geometric kernel. -/
def metabelianPrimaryKernelComparison :
    TopologicalAbelianization G ≃ₜ* TopologicalAbelianization P :=
  (metabelianAbelianizationEquiv G).trans (TopologicalAbelianization.congr E)

theorem metabelianPrimaryKernelComparison_projection (z : MaxSolvQuot G 2) :
    metabelianPrimaryKernelComparison E (metabelianAbelianProjection G z) =
      TopologicalAbelianization.mk _ (E z) := by
  change TopologicalAbelianization.congr E
    (metabelianAbelianizationEquiv G (metabelianAbelianProjection G z)) = _
  rw [metabelianAbelianizationEquiv_projection, TopologicalAbelianization.congr_apply_mk]

/-- The same retained cusp parameter yields the corresponding primary range. -/
theorem metabelianPrimaryKernelComparison_parameter_range {Z : Type*} [Group Z]
    (f : Z →* MaxSolvQuot G 2) :
    (((metabelianAbelianProjection G).toMonoidHom.comp f).range).map
        (metabelianPrimaryKernelComparison E).toMonoidHom =
      ((TopologicalAbelianization.mk P).comp (E.toMonoidHom.comp f)).range := by
  rw [← MonoidHom.range_comp]
  apply congrArg MonoidHom.range
  apply MonoidHom.ext
  intro z
  exact metabelianPrimaryKernelComparison_projection E (f z)

end One

/-- Primary range equality transports through both literal kernel identifications. -/
theorem metabelianPrimaryKernelComparison_map_iff
    {G H P Q : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (E : MaxSolvQuot G 2 ≃ₜ* P) (F : MaxSolvQuot H 2 ≃ₜ* Q) (α : P ≃ₜ* Q)
    (I : Subgroup (TopologicalAbelianization G)) (J : Subgroup (TopologicalAbelianization H)) :
    let e := metabelianPrimaryKernelComparison E
    let f := metabelianPrimaryKernelComparison F
    let α₀ := metabelianInducedAbelianEquiv ((E.trans α).trans F.symm)
    (I.map e.toMonoidHom).map (TopologicalAbelianization.congr α).toMonoidHom =
        J.map f.toMonoidHom ↔ I.map α₀.toMonoidHom = J := by
  intro e f α₀
  have h : f.toMonoidHom.comp α₀.toMonoidHom =
      (TopologicalAbelianization.congr α).toMonoidHom.comp e.toMonoidHom := by
    apply MonoidHom.ext
    intro z
    obtain ⟨w, rfl⟩ := metabelianAbelianProjection_surjective G z
    have he : F (((E.trans α).trans F.symm) w) = α (E w) := F.apply_symm_apply _
    change f (α₀ (metabelianAbelianProjection G w)) =
      TopologicalAbelianization.congr α (e (metabelianAbelianProjection G w))
    rw [show α₀ = metabelianInducedAbelianEquiv ((E.trans α).trans F.symm) from rfl,
      metabelianInducedAbelianEquiv_projection]
    change metabelianPrimaryKernelComparison F
      (metabelianAbelianProjection H (((E.trans α).trans F.symm) w)) =
        TopologicalAbelianization.congr α
          (metabelianPrimaryKernelComparison E (metabelianAbelianProjection G w))
    rw [metabelianPrimaryKernelComparison_projection,
      metabelianPrimaryKernelComparison_projection, TopologicalAbelianization.congr_apply_mk, he]
  constructor
  · intro hh
    apply Subgroup.map_injective (f := f.toMonoidHom) f.injective
    rw [Subgroup.map_map, h, ← Subgroup.map_map]
    exact hh
  · intro hh
    rw [Subgroup.map_map, ← h, ← Subgroup.map_map, hh]

/-- The marked primary map sends a named element if and only if the
corresponding element is sent on the abelianized actual marked kernel. -/
theorem metabelianPrimaryKernelComparison_apply_iff
    {P Q Γ G H : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (q : P →* Γ) (r : Q →* Γ)
    (E : MaxSolvQuot G 2 ≃ₜ* q.ker) (F : MaxSolvQuot H 2 ≃ₜ* r.ker)
    (β : OverQuotientEquiv q r) (a : MaxSolvQuot G 2) (b : MaxSolvQuot H 2) :
    let βK := kernelContinuousMulEquiv β.val q r β.property
    let D := (E.trans βK).trans F.symm
    metabelianInducedAbelianEquiv D (metabelianAbelianProjection G a) =
        metabelianAbelianProjection H b ↔
      TopologicalAbelianization.mk _ (βK (E a)) = TopologicalAbelianization.mk _ (F b) := by
  intro βK D
  rw [metabelianInducedAbelianEquiv_projection]
  let f := (metabelianAbelianizationEquiv H).trans (TopologicalAbelianization.congr F)
  have h (z : MaxSolvQuot H 2) :
      f (metabelianAbelianProjection H z) = TopologicalAbelianization.mk _ (F z) := by
    change TopologicalAbelianization.congr F
      (metabelianAbelianizationEquiv H (metabelianAbelianProjection H z)) = _
    rw [metabelianAbelianizationEquiv_projection, TopologicalAbelianization.congr_apply_mk]
  have hD : F (D a) = βK (E a) := F.apply_symm_apply _
  rw [← f.injective.eq_iff, h, h, hD]

end AnabelianGeometry.WeightFiltration
