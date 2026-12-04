/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OpenSpecializationAbelianSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationCriterionFibreTransport

/-! # Mixed and abelian specialization in the same fibre coordinates -/

@[expose] public section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

variable {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
  [CompactSpace G] [CompactSpace G'] [CompactSpace H] [CompactSpace H']
  (sigma : Set ℕ)

local notation "M[" T "]" => MixedAbelianProSigma.Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

/-- Transport a fixed mixed map and its actual full abelian specialization
through the same fibre coordinates. The mixed coordinates may already have
been chosen for the original arithmetic action. The finite criterion and the
abelianization square then hold for these specific transported maps. -/
theorem openSpecialization_transport_mixedAndAbelian
    (q : G →ₜ* G') (M : M[G] ≃ₜ* M[G']) (A : Ab[G] ≃ₜ* Ab[G'])
    (hM : ∀ z, M (MixedAbelianProSigma.mk sigma z) = MixedAbelianProSigma.mk sigma (q z))
    (hA : ∀ z, A z = TopologicalAbelianization.map q z)
    (B : H ≃ₜ* H') (sp : M[G] →ₜ* M[H]) (f : Ab[G] →ₜ* Ab[H])
    (hs : Function.Surjective sp) (hfin : FiniteSpecializationFactorCriterion sp)
    (hAb : (TopologicalAbelianization.map sp).comp (a[G]) = (a[H]).comp f) :
    let v := MixedAbelianProSigma.congr sigma B
    let b := TopologicalAbelianization.congr B
    let S := (ContinuousMonoidHom.toContinuousMonoidHom v).comp
      (sp.comp (ContinuousMonoidHom.toContinuousMonoidHom M.symm))
    let F := (ContinuousMonoidHom.toContinuousMonoidHom b).comp
      (f.comp (ContinuousMonoidHom.toContinuousMonoidHom A.symm))
    (∀ z, S (M z) = v (sp z)) ∧ (∀ z, F (A z) = b (f z)) ∧
      Function.Surjective S ∧ FiniteSpecializationFactorCriterion S ∧
      (TopologicalAbelianization.map S).comp (a[G']) = (a[H']).comp F := by
  intro v b S F
  have hS (z : M[G]) : S (M z) = v (sp z) :=
    congrArg (fun w => v (sp w)) (M.symm_apply_apply z)
  have hF (z : Ab[G]) : F (A z) = b (f z) :=
    congrArg (fun w => b (f w)) (A.symm_apply_apply z)
  have hA' (z : G) : A (TopologicalAbelianization.mk G z) =
      TopologicalAbelianization.mk G' (q z) := hA _
  exact ⟨hS, hF, v.surjective.comp (hs.comp M.symm.surjective),
    finiteSpecializationFactorCriterion_of_comparisonSquare sp S M v hS hfin,
    abelianizationMap_openSpecialization_of_fibreComparisons sigma q M A hM hA'
      B sp S f F hAb hS hF⟩

/-- If the shared generic coordinates were already compared on their
abelianizations, use that square for the same transported specialization. -/
theorem openSpecialization_transport_mixedAndAbelian_of_abelianSquare
    (M : M[G] ≃ₜ* M[G']) (A : Ab[G] ≃ₜ* Ab[G'])
    (hGen : ∀ z, TopologicalAbelianization.congr M (a[G] z) = a[G'] (A z))
    (B : H ≃ₜ* H') (sp : M[G] →ₜ* M[H]) (f : Ab[G] →ₜ* Ab[H])
    (hs : Function.Surjective sp) (hfin : FiniteSpecializationFactorCriterion sp)
    (hAb : (TopologicalAbelianization.map sp).comp (a[G]) = (a[H]).comp f) :
    let v := MixedAbelianProSigma.congr sigma B
    let b := TopologicalAbelianization.congr B
    let S := (ContinuousMonoidHom.toContinuousMonoidHom v).comp
      (sp.comp (ContinuousMonoidHom.toContinuousMonoidHom M.symm))
    let F := (ContinuousMonoidHom.toContinuousMonoidHom b).comp
      (f.comp (ContinuousMonoidHom.toContinuousMonoidHom A.symm))
    (∀ z, S (M z) = v (sp z)) ∧ (∀ z, F (A z) = b (f z)) ∧
      Function.Surjective S ∧ FiniteSpecializationFactorCriterion S ∧
      (TopologicalAbelianization.map S).comp (a[G']) = (a[H']).comp F := by
  intro v b S F
  have hS (z : M[G]) : S (M z) = v (sp z) :=
    congrArg (fun w => v (sp w)) (M.symm_apply_apply z)
  have hF (z : Ab[G]) : F (A z) = b (f z) :=
    congrArg (fun w => b (f w)) (A.symm_apply_apply z)
  have hMix (z : Ab[M[G]]) :
      TopologicalAbelianization.map S (TopologicalAbelianization.congr M z) =
        TopologicalAbelianization.congr v (TopologicalAbelianization.map sp z) := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk M[G] z
    exact congrArg (TopologicalAbelianization.mk M[H']) (hS w)
  have hClosed (z : Ab[H]) :
      TopologicalAbelianization.congr v (a[H] z) = a[H'] (b z) := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk H z
    exact congrArg (TopologicalAbelianization.mk M[H'])
      (MixedAbelianProSigma.congr_apply_mk sigma B w)
  refine ⟨hS, hF, v.surjective.comp (hs.comp M.symm.surjective),
    finiteSpecializationFactorCriterion_of_comparisonSquare sp S M v hS hfin, ?_⟩
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := A.surjective z
  change TopologicalAbelianization.map S (a[G'] (A w)) = a[H'] (F (A w))
  calc
    _ = TopologicalAbelianization.map S (TopologicalAbelianization.congr M (a[G] w)) :=
      congrArg (TopologicalAbelianization.map S) (hGen w).symm
    _ = TopologicalAbelianization.congr v (TopologicalAbelianization.map sp (a[G] w)) := hMix _
    _ = TopologicalAbelianization.congr v (a[H] (f w)) :=
      congrArg (TopologicalAbelianization.congr v) (DFunLike.congr_fun hAb w)
    _ = a[H'] (b (f w)) := hClosed _
    _ = a[H'] (F (A w)) := congrArg (a[H']) (hF w).symm

omit [CompactSpace G] [CompactSpace G'] [CompactSpace H] [CompactSpace H'] in
/-- The abelian specialization sent to the original fibres is identical whether
one starts with the literal points or with their descended and repointed charts. -/
theorem transportedAbelianSpecialization_eq_of_repointing
    {D C : Type u} [Group D] [Group C] [TopologicalSpace D] [TopologicalSpace C]
    [IsTopologicalGroup D] [IsTopologicalGroup C]
    (E : D ≃ₜ* G) (B : H ≃ₜ* C) (V : H ≃ₜ* H') (A : Ab[G] ≃ₜ* Ab[G'])
    (f : Ab[G] →ₜ* Ab[H]) (f₀ : Ab[D] →ₜ* Ab[C])
    (h : ∀ z, f₀ z = TopologicalAbelianization.congr B (f (TopologicalAbelianization.congr E z))) :
    (ContinuousMonoidHom.toContinuousMonoidHom
      (TopologicalAbelianization.congr (B.symm.trans V))).comp
      (f₀.comp (ContinuousMonoidHom.toContinuousMonoidHom
        ((TopologicalAbelianization.congr E).trans A).symm)) =
      (ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr V)).comp
        (f.comp (ContinuousMonoidHom.toContinuousMonoidHom A.symm)) := by
  apply ContinuousMonoidHom.ext
  intro z
  let x := A.symm z
  let D₀ := TopologicalAbelianization.congr E
  change TopologicalAbelianization.congr (B.symm.trans V) (f₀ (D₀.symm x)) =
    TopologicalAbelianization.congr V (f x)
  rw [h, D₀.apply_symm_apply]
  obtain ⟨w, hw⟩ := TopologicalAbelianization.surjective_mk H (f x)
  rw [← hw, TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk,
    TopologicalAbelianization.congr_apply_mk]
  change TopologicalAbelianization.mk H' (V (B.symm (B w))) = _
  rw [B.symm_apply_apply]

end AnabelianGeometry.WeightFiltration
