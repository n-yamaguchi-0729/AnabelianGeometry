/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.SchemeTheory.FiniteEtale.BaseChange.PullbackComposition

/-! # The generic projection between original and completed proper fibres -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The original and completed proper generic fibres are related by the
actual coefficient base change. Compatibility of the actions on the two
base coordinates supplies compatibility with the original projection. -/
theorem exists_properGenericCoefficientProjection
    {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    {X A R : Scheme} (c : X ⟶ A) (b : R ⟶ A)
    (a : Spec (.of F) ⟶ A) (η : Spec (.of L) ⟶ R)
    (g : K →+* L)
    (h : η ≫ b = Spec.map (CommRingCat.ofHom g) ≫ Spec.algebraMap F K ≫ a) :
    let e := Spec.map (CommRingCat.ofHom g)
    let β := Spec.algebraMap F K
    let f := pullback.fst b c
    let p := pullback.snd b c
    let X₀ := pullback a c
    let f₀ := (𝟙 X₀) ≫ pullback.fst a c
    let p₀ := pullback.snd a c
    let W := pullback f η
    let V := pullback β f₀
    ∃ P : W ⟶ V,
      IsPullback (pullback.snd f η) P e (pullback.fst β f₀) ∧
      P ≫ pullback.snd β f₀ ≫ p₀ = pullback.fst f η ≫ p ∧
      ∀ (U : W ≅ W) (α : L ≃+* L) (σ : Gal(K/F)),
        U.hom ≫ pullback.snd f η =
          pullback.snd f η ≫ Spec.map (CommRingCat.ofHom α.toRingHom) →
        U.hom ≫ pullback.fst f η ≫ p = pullback.fst f η ≫ p →
        α.toRingHom.comp g = g.comp σ.toRingHom →
        U.hom ≫ P = P ≫ (coefficientBaseChangeIso F K f₀ σ).hom := by
  intro e β f p X₀ f₀ p₀ W V
  have hx : IsPullback f₀ p₀ a c := by
    change IsPullback ((𝟙 _) ≫ _) _ _ _
    rw [Category.id_comp]
    exact IsPullback.of_hasPullback a c
  have hV : IsPullback (pullback.fst β f₀) (pullback.snd β f₀ ≫ p₀) (β ≫ a) c :=
    (IsPullback.of_hasPullback β f₀).paste_vert hx
  have hW : IsPullback (pullback.snd f η) (pullback.fst f η ≫ p)
      (e ≫ (β ≫ a)) c :=
    h ▸ (IsPullback.of_hasPullback f η).flip.paste_vert (IsPullback.of_hasPullback b c)
  let P := hV.lift (pullback.snd f η ≫ e) (pullback.fst f η ≫ p)
    ((Category.assoc _ _ _).trans hW.w)
  have hP₁ : P ≫ pullback.fst β f₀ = pullback.snd f η ≫ e := hV.lift_fst _ _ _
  have hP₂ : P ≫ pullback.snd β f₀ ≫ p₀ = pullback.fst f η ≫ p := hV.lift_snd _ _ _
  have hP : IsPullback (pullback.snd f η) P e (pullback.fst β f₀) := by
    apply (IsPullback.paste_vert_iff hV hP₁.symm).mp
    rw [hP₂]
    exact hW
  refine ⟨P, hP, hP₂, ?_⟩
  intro U α σ hU₁ hU₂ hCoeff
  have he : Spec.map (CommRingCat.ofHom α.toRingHom) ≫ e =
      e ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hCoeff]
  apply hV.hom_ext
  · rw [Category.assoc U.hom, hP₁, ← Category.assoc, hU₁, Category.assoc, he, Category.assoc P,
      coefficientBaseChangeIso_hom_fst, ← Category.assoc P, hP₁, Category.assoc]
  · rw [Category.assoc U.hom, hP₂, hU₂, Category.assoc P,
      ← Category.assoc (coefficientBaseChangeIso F K f₀ σ).hom,
      coefficientBaseChangeIso_hom_snd, hP₂]

end AnabelianGeometry.WeightFiltration
