/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedCurveGeometry
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.AffineMarkedPoleComplement

/-! # Factoring the actual marked open and remaining sections through one native pole chart -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- Use the complement of the actual selected section power on the chosen
model itself. The full marked open and the remaining labels factor through
its inclusion, with their original ranges. -/
theorem exists_nativeMarkedOpen_factorThroughPoleComplement
    {A : Type} [CommRing A] {C X : Scheme} (c : C ⟶ Spec (.of A)) [IsSeparated c]
    (j : X ⟶ C) [IsOpenImmersion j] {M : Type}
    (m : M → (Spec (.of A) ⟶ C)) (hm : ∀ t, m t ≫ c = 𝟙 _)
    (hInj : ∀ z : Spec (.of A), Function.Injective (fun t => m t z))
    (hBoundary : (Set.range j)ᶜ = ⋃ t, Set.range (m t))
    (pole : M) (degree : ℕ) (hDegree : degree ≠ 0) :
    let O := ((m pole).ker ^ degree).supportComplement
    let U := (O : Scheme)
    let q : U ⟶ C := O.ι
    ∃ (a : X ⟶ U) (n : {t : M // t ≠ pole} → (Spec (.of A) ⟶ U)),
      IsOpenImmersion a ∧ a ≫ q = j ∧ (Set.range q)ᶜ = Set.range (m pole) ∧
      (∀ t, n t ≫ q = m t.val) ∧ (Set.range a)ᶜ = ⋃ t, Set.range (n t) := by
  intro O U q
  have hId : IsClosedImmersion (m pole ≫ c) := by rw [hm]; infer_instance
  let : IsClosedImmersion (m pole) := IsClosedImmersion.of_comp (m pole) c
  have hPole : (Set.range q)ᶜ = Set.range (m pole) := by
    change (Set.range O.ι)ᶜ = _
    rw [Scheme.Opens.range_ι]
    change (((m pole).ker ^ degree).support : Set C)ᶜᶜ = _
    rw [compl_compl, Scheme.IdealSheafData.support_pow _ degree hDegree,
      Scheme.Hom.support_ker, (m pole).isClosedEmbedding.isClosed_range.closure_eq]
  have hO : Set.range q = (Set.range (m pole))ᶜ := by rw [← hPole, compl_compl]
  have hFull : Set.range j ⊆ Set.range q := by
    intro z hz
    rw [hO, Set.mem_compl_iff]
    intro hPoleZ
    have hz' : z ∈ (Set.range j)ᶜ := by
      rw [hBoundary]
      exact Set.mem_iUnion.mpr ⟨pole, hPoleZ⟩
    exact hz' hz
  have hRem (t : {t : M // t ≠ pole}) : Set.range (m t.val) ⊆ Set.range q := by
    intro z hz
    rw [hO, Set.mem_compl_iff]
    intro hPoleZ
    exact (Set.disjoint_left.mp (originalMarkedSections_disjoint_ranges c m hm hInj
      t.val pole t.property)) hz hPoleZ
  let a := IsOpenImmersion.lift q j hFull
  let n (t : {t : M // t ≠ pole}) := IsOpenImmersion.lift q (m t.val) (hRem t)
  have ha : a ≫ q = j := IsOpenImmersion.lift_fac q j hFull
  have hn (t : {t : M // t ≠ pole}) : n t ≫ q = m t.val :=
    IsOpenImmersion.lift_fac q (m t.val) (hRem t)
  have hqInj : Function.Injective q := q.isOpenEmbedding.injective
  refine ⟨a, n, inferInstance, ha, hPole, hn, ?_⟩
  ext z
  constructor
  · intro hz
    have hz' : q z ∈ (Set.range j)ᶜ := by
      intro hj
      obtain ⟨w, hw⟩ := hj
      have hw' : q (a w) = j w := congrArg (fun l : X ⟶ C => l w) ha
      exact hz ⟨w, hqInj (hw'.trans hw)⟩
    rw [hBoundary] at hz'
    obtain ⟨t, v, hv⟩ := Set.mem_iUnion.mp hz'
    have hne : t ≠ pole := by
      intro h
      subst t
      exact (show q z ∈ (Set.range (m pole))ᶜ by rw [← hO]; exact ⟨z, rfl⟩) ⟨v, hv⟩
    refine Set.mem_iUnion.mpr ⟨⟨t, hne⟩, v, hqInj ?_⟩
    exact (congrArg (fun l : Spec (.of A) ⟶ C => l v) (hn ⟨t, hne⟩)).trans hv
  · intro hz haZ
    obtain ⟨t, v, hv⟩ := Set.mem_iUnion.mp hz
    obtain ⟨w, hw⟩ := haZ
    have hqz : q z ∈ (Set.range j)ᶜ := by
      rw [hBoundary]
      exact Set.mem_iUnion.mpr ⟨t.val, v,
        (congrArg (fun l : Spec (.of A) ⟶ C => l v) (hn t)).symm.trans (congrArg q hv)⟩
    exact hqz ⟨w, (congrArg (fun l : X ⟶ C => l w) ha).symm.trans (congrArg q hw)⟩

end AnabelianGeometry.WeightFiltration
