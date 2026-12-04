/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterActualGenericCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleChartTransport

/-! # Higher normalized functions on the original generator chart -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open AlgebraicGeometry.RelPicard.LFP.StageTransport

namespace AnabelianGeometry.WeightFiltration

/-- Transport between two equal chart opens commutes with the actual map of
sections for every coefficient extension square. -/
theorem appLE_sameChartTransport_comm
    {X Y : Scheme} (φ : Y ⟶ X) (UH UL : X.Opens) (VH VL : Y.Opens)
    (hH : VH ≤ φ ⁻¹ᵁ UH) (hL : VL ≤ φ ⁻¹ᵁ UL)
    (hx : UL ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ UH) (hy : VL ≤ (𝟙 Y : Y ⟶ Y) ⁻¹ᵁ VH)
    (z : Γ(X, UH)) :
    (𝟙 Y : Y ⟶ Y).appLE VH VL hy (φ.appLE UH VH hH z) =
      φ.appLE UL VL hL ((𝟙 X : X ⟶ X).appLE UH UL hx z) := by
  let leftLE := hy.trans ((TopologicalSpace.Opens.map (𝟙 Y : Y ⟶ Y).base).map (homOfLE hH)).le
  let rightLE := hL.trans ((TopologicalSpace.Opens.map φ.base).map (homOfLE hx)).le
  have hComp : (𝟙 Y : Y ⟶ Y) ≫ φ = φ ≫ 𝟙 X :=
    (Category.id_comp φ).trans (Category.comp_id φ).symm
  have hMap : φ.appLE UH VH hH ≫ (𝟙 Y : Y ⟶ Y).appLE VH VL hy =
      (𝟙 X : X ⟶ X).appLE UH UL hx ≫ φ.appLE UL VL hL :=
    (Scheme.Hom.appLE_comp_appLE (𝟙 Y) φ UH VH VL hH hy).trans
      ((Scheme.Hom.appLE_congr_hom hComp UH VL leftLE rightLE).trans
        (Scheme.Hom.appLE_comp_appLE φ (𝟙 X) UH UL VL hx hL).symm)
  exact congrArg (fun q : Γ(X, UH) ⟶ Γ(Y, VL) => q z) hMap

/-- Both positive powers of the same pole have the same affine complement.
The higher normalized coefficients on the generator chart therefore carry
an actual normalized-basis certificate, via the identity map of the curve. -/
theorem isNormalizedMarkedCoefficientFamily_on_positivePoleComplement
    {k J : Type} [Field k] {X : Scheme} (c : X ⟶ Spec (.of k))
    (s : Spec (.of k) ⟶ X) (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (H I : X.IdealSheafData) (hH : H = s.ker ^ m) (hI : I = s.ker ^ n)
    (hInv : H.IsInvertible) [Nonempty I.supportComplement] :
    let _ : Module k Γ(H.invModule, ⊤) := moduleSectionsOfHom c H.invModule ⊤
    ∀ b : Module.Basis J k Γ(H.invModule, ⊤),
      ∃ hOpen : (𝟙 X : X ⟶ X) ⁻¹ᵁ H.supportComplement = I.supportComplement,
        IsNormalizedMarkedCoefficientFamily c s I.supportComplement
          (fun i => (𝟙 X : X ⟶ X).appLE H.supportComplement I.supportComplement hOpen.ge
            (markedPoleSectionFunction H hInv (b i))) := by
  intro sectionsModule b
  have hEq : H.supportComplement = I.supportComplement := by
    change H.support.compl = I.support.compl
    rw [hH, hI, Scheme.IdealSheafData.support_pow _ m hm, Scheme.IdealSheafData.support_pow _ n hn]
  have hOpen : (𝟙 X : X ⟶ X) ⁻¹ᵁ H.supportComplement = I.supportComplement := by
    apply SetLike.coe_injective
    change id ⁻¹' (H.supportComplement : Set X) = (I.supportComplement : Set X)
    rw [Set.preimage_id, hEq]
  let : Algebra k Γ(X, H.supportComplement) := algebraOfHom c H.supportComplement
  let : Algebra k Γ(X, I.supportComplement) := algebraOfHom c I.supportComplement
  obtain ⟨e, he⟩ := exists_transportAlgEquiv (𝟙 X) hOpen c c (Category.id_comp c)
  have hNonempty : Nonempty H.supportComplement := by
    rw [hEq]
    infer_instance
  refine ⟨hOpen, m, hm, H, hH, hInv, hNonempty, b, e, ?_⟩
  funext i
  exact (he _).symm

end AnabelianGeometry.WeightFiltration
