/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.RelativeNativeMarkedPolePower

/-! # Marking evaluations across the native scalar chart isomorphism -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf.AlgebraicGeometry
open RelPicard.LFP.StageTransport

namespace AnabelianGeometry.WeightFiltration

/-- A base-linear isomorphism of two marked models identifies their pole
complements and the actual evaluations at each retained section. The
coefficient ring can be a valuation ring. -/
theorem exists_markedPoleChartAlgEquiv_preservingEvaluations
    {A M : Type} [CommRing A] {X Y : Scheme}
    (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of A)) [IsSeparated c] [IsSeparated d]
    (E : Y ≅ X) (hE : E.hom ≫ c = d)
    (s : M → (Spec (.of A) ⟶ X)) (t : M → (Spec (.of A) ⟶ Y))
    (hs : ∀ m, s m ≫ c = 𝟙 _) (ht : ∀ m, t m ≫ d = 𝟙 _)
    (hMark : ∀ m, t m ≫ E.hom = s m) (m₀ : M) (n : ℕ) :
    let I := (s m₀).ker ^ n
    let J := (t m₀).ker ^ n
    let U := I.supportComplement
    let V := J.supportComplement
    let _ : Algebra A Γ(X, U) := algebraOfHom c U
    let _ : Algebra A Γ(Y, V) := algebraOfHom d V
    ∀ (hU : ∀ m : {i // i ≠ m₀}, ⊤ ≤ (s m.val) ⁻¹ᵁ U)
      (hV : ∀ m : {i // i ≠ m₀}, ⊤ ≤ (t m.val) ⁻¹ᵁ V),
    ∃ (hOpen : E.hom ⁻¹ᵁ U = V) (e : Γ(X, U) ≃ₐ[A] Γ(Y, V)),
      (∀ z, e z = E.hom.appLE U V hOpen.ge z) ∧
      ∀ m : {i // i ≠ m₀},
        (affineMarkedSectionEvaluation d (t m.val) (ht m.val) V (hV m)).comp e.toAlgHom =
          affineMarkedSectionEvaluation c (s m.val) (hs m.val) U (hU m) := by
  intro I J U V algU algV hU hV
  have hCart : IsPullback E.hom d c (𝟙 _) :=
    (IsPullback.of_id_fst (f := c)).of_iso' E (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (Category.comp_id _).symm (hE.trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hIdeal : I.comap E.hom = J := markedPolePower_comap_of_cartesianSection
    c d (𝟙 _) E.hom hCart (s m₀) (t m₀) (hs m₀) (ht m₀)
    ((hMark m₀).trans (Category.id_comp _).symm) n
  have hOpen : E.hom ⁻¹ᵁ U = V := by
    apply SetLike.coe_injective
    change E.hom ⁻¹' (I.support : Set X)ᶜ = (J.support : Set Y)ᶜ
    rw [← hIdeal, Scheme.IdealSheafData.support_comap, Set.preimage_compl]
    rfl
  obtain ⟨e, he⟩ := exists_transportAlgEquiv E.hom hOpen c d hE
  refine ⟨hOpen, e, he, fun m => ?_⟩
  ext z
  change affineMarkedSectionEvaluation d (t m.val) (ht m.val) V (hV m) (e z) = _
  rw [he z]
  have hSpecId : Spec.algebraMap A A = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (algebraMap A A)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hSquare : t m.val ≫ E.hom = Spec.algebraMap A A ≫ s m.val := by
    rw [hMark, hSpecId, Category.id_comp]
  exact (affineMarkedSectionEvaluation_baseChange c d (s m.val) (hs m.val) (t m.val) (ht m.val)
    E.hom hSquare U V hOpen.ge (hU m) (hV m) z).trans (Algebra.algebraMap_self_apply _)

end AnabelianGeometry.WeightFiltration
