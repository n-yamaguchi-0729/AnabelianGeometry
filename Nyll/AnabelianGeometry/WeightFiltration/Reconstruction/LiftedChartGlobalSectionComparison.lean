/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PlaceLiftedOpenIsoSquares
public import Nyll.SchemeTheory.Morphisms.MarkedAffineSectionEvaluation

/-! # Specialization and markings on the global sections of the chosen charts -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AnabelianGeometry.WeightFiltration

private theorem markedSectionEvaluation_eq_chartAppTop
    {A : Type} [CommRing A] {X U : Scheme} (c : X ⟶ Spec (.of A))
    (j : U ⟶ X) (O : X.Opens) (hj : ⊤ ≤ j ⁻¹ᵁ O) (m : Spec (.of A) ⟶ U)
    (hm : (m ≫ j) ≫ c = 𝟙 _) (hO : ⊤ ≤ (m ≫ j) ⁻¹ᵁ O) (z : Γ(X, O)) :
    affineMarkedSectionEvaluation c (m ≫ j) hm O hO z =
      (Scheme.ΓSpecIso (.of A)).hom (m.appTop (j.appLE O ⊤ hj z)) := by
  rw [affineMarkedSectionEvaluation_apply]
  have hComp : (m ≫ j).appLE O ⊤ hO = j.appLE O ⊤ hj ≫ m.appTop :=
    (Scheme.Hom.appLE_comp_appLE m j O ⊤ ⊤ hj (m.opens_le_preimage_top ⊤)).symm.trans
      (congrArg (j.appLE O ⊤ hj ≫ ·) (Scheme.Hom.appLE_top_eq_appTop m))
  exact congrArg (fun t : Γ(X, O) ⟶ Γ(Spec (.of A), ⊤) =>
    (Scheme.ΓSpecIso (.of A)).hom (t z)) hComp

/-- Transport the lifted solution of the literal marked equations to global
sections of the actual affine charts of the chosen model. The ambient
isomorphism and its chart restriction give the same residue map. -/
theorem exists_chartAlgEquiv_lifting_markedSectionEquations
    {A k : Type} [CommRing A] [Field k] {X Y Xₛ Yₛ U V Uₛ Vₛ : Scheme}
    (c : X ⟶ Spec (.of A)) (d : Y ⟶ Spec (.of A))
    (cs : Xₛ ⟶ Spec (.of k)) (ds : Yₛ ⟶ Spec (.of k))
    (j : U ⟶ X) (i : V ⟶ Y) (js : Uₛ ⟶ Xₛ) (is : Vₛ ⟶ Yₛ)
    [IsOpenImmersion j] [IsOpenImmersion i] [IsOpenImmersion js] [IsOpenImmersion is]
    (a : Uₛ ⟶ U) (b : Vₛ ⟶ V) (P : Xₛ ⟶ X) (Q : Yₛ ⟶ Y)
    (hA : a ≫ j = js ≫ P) (hB : b ≫ i = is ≫ Q)
    (T : Xₛ ≅ Yₛ) (Es : Uₛ ≅ Vₛ) (hT : Es.hom ≫ is = js ≫ T.hom)
    (O : X.Opens) (W : Y.Opens) (Os : Xₛ.Opens) (Ws : Yₛ.Opens)
    (hO : O = j ''ᵁ ⊤) (hW : W = i ''ᵁ ⊤) (hOs : Os = js ''ᵁ ⊤) (hWs : Ws = is ''ᵁ ⊤)
    (hP : Os ≤ P ⁻¹ᵁ O) (hQ : Ws ≤ Q ⁻¹ᵁ W) (hT' : Os ≤ T.hom ⁻¹ᵁ Ws)
    {M : Type} (m : M → (Spec (.of A) ⟶ U)) (n : M → (Spec (.of A) ⟶ V))
    (hm : ∀ t, (m t ≫ j) ≫ c = 𝟙 _) (hn : ∀ t, (n t ≫ i) ≫ d = 𝟙 _)
    (hmO : ∀ t, ⊤ ≤ (m t ≫ j) ⁻¹ᵁ O) (hnW : ∀ t, ⊤ ≤ (n t ≫ i) ⁻¹ᵁ W) :
    let _ : Algebra A Γ(X, O) := algebraOfHom c O
    let _ : Algebra A Γ(Y, W) := algebraOfHom d W
    let _ : Algebra A Γ(U, ⊤) :=
      ((j ≫ c).appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom).toAlgebra
    let _ : Algebra A Γ(V, ⊤) :=
      ((i ≫ d).appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom).toAlgebra
    ∀ E : Γ(Y, W) ≃ₐ[A] Γ(X, O),
    (∀ z, P.appLE O Os hP (E z) = T.hom.appLE Ws Os hT' (Q.appLE W Ws hQ z)) →
    (∀ t z, affineMarkedSectionEvaluation c (m t ≫ j) (hm t) O (hmO t) (E z) =
      affineMarkedSectionEvaluation d (n t ≫ i) (hn t) W (hnW t) z) →
    ∃ E' : Γ(V, ⊤) ≃ₐ[A] Γ(U, ⊤),
      a.appTop.hom.comp E'.toRingHom = Es.hom.appTop.hom.comp b.appTop.hom ∧
      ∀ t, (m t).appTop.hom.comp E'.toRingHom = (n t).appTop.hom := by
  intro algX algY algU algV E hReduction hMark
  obtain ⟨EU, hEU⟩ := exists_chartGlobalSectionsAlgEquiv c j O hO
  obtain ⟨EV, hEV⟩ := exists_chartGlobalSectionsAlgEquiv d i W hW
  obtain ⟨EUs, hEUs⟩ := exists_chartGlobalSectionsAlgEquiv cs js Os hOs
  obtain ⟨EVs, hEVs⟩ := exists_chartGlobalSectionsAlgEquiv ds is Ws hWs
  let E' := EV.symm.trans (E.trans EU)
  have hJ : ⊤ ≤ j ⁻¹ᵁ O := by rw [hO, j.preimage_image_eq]
  have hI : ⊤ ≤ i ⁻¹ᵁ W := by rw [hW, i.preimage_image_eq]
  have hJs : ⊤ ≤ js ⁻¹ᵁ Os := by rw [hOs, js.preimage_image_eq]
  have hIs : ⊤ ≤ is ⁻¹ᵁ Ws := by rw [hWs, is.preimage_image_eq]
  have hP' (z : Γ(X, O)) : EUs (P.appLE O Os hP z) = a.appTop (EU z) := by
    rw [hEUs, hEU]
    exact congrArg (fun t : Γ(X, O) ⟶ Γ(Uₛ, ⊤) => t z)
      (appLE_comp_chartGlobalSections js j a P hA Os O hJs hJ hP)
  have hQ' (z : Γ(Y, W)) : EVs (Q.appLE W Ws hQ z) = b.appTop (EV z) := by
    rw [hEVs, hEV]
    exact congrArg (fun t : Γ(Y, W) ⟶ Γ(Vₛ, ⊤) => t z)
      (appLE_comp_chartGlobalSections is i b Q hB Ws W hIs hI hQ)
  have hT'' (z : Γ(Yₛ, Ws)) : EUs (T.hom.appLE Ws Os hT' z) = Es.hom.appTop (EVs z) := by
    rw [hEUs, hEVs]
    exact congrArg (fun t : Γ(Yₛ, Ws) ⟶ Γ(Uₛ, ⊤) => t z)
      (appLE_comp_chartGlobalSections js is Es.hom T.hom hT Os Ws hJs hIs hT')
  refine ⟨E', ?_, fun t => ?_⟩
  · apply RingHom.ext
    intro z
    let w := EV.symm z
    change a.appTop (EU (E w)) = Es.hom.appTop (b.appTop z)
    rw [← hP', hReduction, hT'', hQ']
    exact congrArg (fun x => Es.hom.appTop (b.appTop x)) (EV.apply_symm_apply z)
  · apply RingHom.ext
    intro z
    let w := EV.symm z
    change (m t).appTop (EU (E w)) = (n t).appTop z
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).injective
    have hw := hMark t w
    rw [markedSectionEvaluation_eq_chartAppTop c j O hJ,
      markedSectionEvaluation_eq_chartAppTop d i W hI, ← hEU, ← hEV,
      show EV w = z from EV.apply_symm_apply z] at hw
    exact hw

end AnabelianGeometry.WeightFiltration
