/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPolePullbackSpan
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf
public import Nyll.SchemeTheory.Morphisms.MarkedAffineSectionEvaluation

/-! # Transport of marked pole charts under proper curve isomorphisms -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover
open AlgebraicCurves.RelativeDivisors CategoryTheory CategoryTheory.Limits
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open AlgebraicGeometry.RelPicard.LFP.StageTransport

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem markedSectionIdealPower_comap_of_iso
    {S X Y : Scheme.{u}} (E : Y ≅ X) (s : S ⟶ X) (t : S ⟶ Y)
    [IsClosedImmersion s] (h : t ≫ E.hom = s) (n : ℕ) :
    (s.ker ^ n).comap E.hom = t.ker ^ n := by
  have hPB : IsPullback t (𝟙 S) E.hom s :=
    IsPullback.of_vert_isIso ⟨h.trans (Category.id_comp s).symm⟩
  have hKer : s.ker.comap E.hom = t.ker := by
    calc
      s.ker.comap E.hom = (pullback.fst E.hom s).ker :=
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion s E.hom).symm
      _ = (hPB.isoPullback.hom ≫ pullback.fst E.hom s).ker :=
        (Scheme.Hom.ker_comp_of_isIso hPB.isoPullback.hom (pullback.fst E.hom s)).symm
      _ = t.ker := congrArg Scheme.Hom.ker hPB.isoPullback_hom_fst
  induction n with
  | zero => simp only [pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
  | succ n ih => rw [pow_succ, pow_succ, Stacks.IdealSheaf.comap_mul, ih, hKer]

private theorem poleChart_preimage_eq
    {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (h : I.comap f = J) : f ⁻¹ᵁ I.supportComplement = J.supportComplement := by
  rw [← h]
  apply SetLike.coe_injective
  change f ⁻¹' (I.support : Set X)ᶜ = ((I.comap f).support : Set Y)ᶜ
  rw [Set.preimage_compl, Scheme.IdealSheafData.support_comap]
  rfl

/-- An isomorphism of the actual marked proper curves induces a chart
isomorphism preserving both complete bounded-pole spans and the evaluations
at all the retained sections. -/
theorem exists_markedPoleChartAlgEquiv_of_iso
    {K M B B' : Type u} [Field K] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K)) [IsSeparated c] [IsSeparated d]
    (E : Y ≅ X) (hE : E.hom ≫ c = d)
    (s : M → (Spec (.of K) ⟶ X)) (t : M → (Spec (.of K) ⟶ Y))
    (hs : ∀ m, s m ≫ c = 𝟙 _) (ht : ∀ m, t m ≫ d = 𝟙 _)
    (hMark : ∀ m, t m ≫ E.hom = s m) (m₀ : M) (n : ℕ) :
    let I := (s m₀).ker ^ n
    let J := (t m₀).ker ^ n
    let U := I.supportComplement
    let V := J.supportComplement
    let _ : Algebra K Γ(X, U) := algebraOfHom c U
    let _ : Algebra K Γ(Y, V) := algebraOfHom d V
    let _ : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
    let _ : Module K Γ(J.invModule, ⊤) := moduleSectionsOfHom d J.invModule ⊤
    ∀ (hI : I.IsInvertible) (hJ : J.IsInvertible)
      (b : Module.Basis B K Γ(I.invModule, ⊤)) (b' : Module.Basis B' K Γ(J.invModule, ⊤))
      (hU : ∀ m : {i // i ≠ m₀}, ⊤ ≤ (s m.val) ⁻¹ᵁ U)
      (hV : ∀ m : {i // i ≠ m₀}, ⊤ ≤ (t m.val) ⁻¹ᵁ V),
    let a := fun i => markedPoleSectionFunction I hI (b i)
    let a' := fun i => markedPoleSectionFunction J hJ (b' i)
    ∃ (hChart : E.hom ⁻¹ᵁ U = V) (e : Γ(X, U) ≃ₐ[K] Γ(Y, V)),
      (∀ z, e z = (E.hom.appLE U V hChart.ge).hom z) ∧
      (∀ m : {i // i ≠ m₀}, (affineMarkedSectionEvaluation d (t m.val) (ht m.val) V (hV m)).comp
        e.toAlgHom = affineMarkedSectionEvaluation c (s m.val) (hs m.val) U (hU m)) ∧
      (∀ i, e (a i) ∈ Submodule.span K (Set.range a')) ∧
      ∀ i, e.symm (a' i) ∈ Submodule.span K (Set.range a) := by
  intro I J U V hA hB hM hN hI hJ b b' hU hV a a'
  let : IsClosedImmersion (s m₀) := isClosedImmersion_of_comp_eq_id c (s m₀) (hs m₀)
  let : IsClosedImmersion (t m₀) := isClosedImmersion_of_comp_eq_id d (t m₀) (ht m₀)
  have hMarkInv (m : M) : s m ≫ E.inv = t m := by
    rw [← hMark m, Category.assoc, E.hom_inv_id, Category.comp_id]
  have hIJ : I.comap E.hom = J := markedSectionIdealPower_comap_of_iso E (s m₀) (t m₀) (hMark m₀) n
  have hJI : J.comap E.inv = I :=
    markedSectionIdealPower_comap_of_iso E.symm (t m₀) (s m₀) (hMarkInv m₀) n
  let hChart := poleChart_preimage_eq E.hom I J hIJ
  let hInvChart := poleChart_preimage_eq E.inv J I hJI
  have hInvBase : E.inv ≫ d = c := by rw [← hE, Iso.inv_hom_id_assoc]
  obtain ⟨e, he⟩ := exists_transportAlgEquiv E.hom hChart c d hE
  obtain ⟨e', he'⟩ := exists_transportAlgEquiv E.inv hInvChart d c hInvBase
  have hInv (z : Γ(Y, V)) : e.symm z = e' z := by
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [e.symm_apply_apply, he, he']
    have hc : E.hom.appLE U V hChart.ge ≫ E.inv.appLE V U hInvChart.ge = 𝟙 _ := by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact (Scheme.Hom.appLE_congr_hom E.inv_hom_id U U _ le_rfl).trans
        ((Scheme.Hom.appLE_eq_app (𝟙 X)).trans (Scheme.Hom.id_app U))
    exact congrArg (fun z : Γ(X, U) ⟶ Γ(X, U) => z w) hc.symm
  refine ⟨hChart, e, he, ?_, ?_, ?_⟩
  · intro m
    ext z
    rw [AlgHom.comp_apply]
    change affineMarkedSectionEvaluation d (t m.val) (ht m.val) V (hV m) (e z) =
      affineMarkedSectionEvaluation c (s m.val) (hs m.val) U (hU m) z
    have hz : e z = (E.hom.appLE U V hChart.ge).hom z := he z
    rw [hz]
    have hSpecId : Spec.algebraMap K K = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap K K)) = _
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    have hSquare : t m.val ≫ E.hom = Spec.algebraMap K K ≫ s m.val := by
      rw [hMark, hSpecId, Category.id_comp]
    exact (affineMarkedSectionEvaluation_baseChange c d (s m.val) (hs m.val) (t m.val) (ht m.val)
      E.hom hSquare U V hChart.ge (hU m) (hV m) z).trans (Algebra.algebraMap_self_apply _)
  · intro i
    rw [he]
    exact markedPoleSectionFunction_pullback_mem_span d E.hom hI hJ hIJ b' (b i)
  · intro i
    rw [hInv, show e' (a' i) = (E.inv.appLE V U hInvChart.ge).hom (a' i) from he' _]
    exact markedPoleSectionFunction_pullback_mem_span c E.inv hJ hI hJI b (b' i)

end AnabelianGeometry.WeightFiltration
