/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedProperCoefficientSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperGenericCoefficientProjection

/-! # The fixed coefficient data for proper specialization -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- The actual completion and residue embeddings give one pair of
proper fibre comparisons. Every element of the original Galois group
acts compatibly on that same pair, with the actual residue label. -/
theorem exists_fixed_properSpecializationCoefficientData
    {A R F E K L : Type} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]
    [Field F] [Field E] [Field K] [Field L] [Algebra F K] [Algebra E L]
    [Algebra (ResidueField A) (ResidueField R)]
    (i : A →+* R) [IsLocalHom i] (j₀ : A →+* F) (j : R →+* E)
    (d : F →+* E) (g : K →+* L)
    (hi : algebraMap (ResidueField A) (ResidueField R) = ResidueField.map i)
    (h₀ : j.comp i = d.comp j₀)
    (h₁ : (algebraMap E L).comp d = g.comp (algebraMap F K))
    (ρ : Gal(K/F) →* Gal(ResidueField R/ResidueField A))
    (hActions : ∀ σ : Gal(K/F), ∃ (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L),
      t.toRingHom.comp i = i ∧
      τ.toRingHom.comp j = j.comp t.toRingHom ∧
      (ρ σ).toRingEquiv = ResidueField.mapEquiv t ∧
      α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom ∧
      α.toRingHom.comp g = g.comp σ.toRingHom)
    {X : Scheme} (c : X ⟶ Spec (.of A)) :
    let κ := ResidueField R
    let k := ResidueField A
    let b := Spec.map (CommRingCat.ofHom i)
    let aₛ := Spec.map (CommRingCat.ofHom (residue A))
    let aη := Spec.map (CommRingCat.ofHom j₀)
    let s := Spec.map (CommRingCat.ofHom (residue R))
    let β := Spec.algebraMap k κ
    let η := Spec.map (CommRingCat.ofHom ((algebraMap E L).comp j))
    let C := pullback b c
    let B := pullback aₛ c
    let X₀ := pullback aη c
    let f := pullback.fst b c
    let cₛ := (𝟙 B) ≫ pullback.fst aₛ c
    let cη := (𝟙 X₀) ≫ pullback.fst aη c
    let V := pullback f s
    let W := pullback f η
    let U := pullback (Spec.algebraMap F K) cη
    ∃ (J : V ≅ pullback β cₛ) (P : W ⟶ U),
      IsPullback (pullback.snd f η) P (Spec.map (CommRingCat.ofHom g))
        (pullback.fst (Spec.algebraMap F K) cη) ∧
      ∀ σ : Gal(K/F), ∃ (D : C ≅ C) (Dη : W ≅ W) (Dₛ : V ≅ V),
        Dη.hom ≫ pullback.fst f η = pullback.fst f η ≫ D.hom ∧
        Dₛ.hom ≫ pullback.fst f s = pullback.fst f s ≫ D.hom ∧
        Dη.hom ≫ P = P ≫ (coefficientBaseChangeIso F K cη σ).hom ∧
        Dₛ.hom ≫ J.hom = J.hom ≫ (coefficientBaseChangeIso k κ cₛ (ρ σ)).hom := by
  intro κ k b aₛ aη s β η C B X₀ f cₛ cη V W U
  have hRing : ((algebraMap E L).comp j).comp i = (g.comp (algebraMap F K)).comp j₀ := by
    rw [RingHom.comp_assoc, h₀, ← RingHom.comp_assoc, h₁]
  have hBase : η ≫ b = Spec.map (CommRingCat.ofHom g) ≫ Spec.algebraMap F K ≫ aη := by
    change Spec.map (CommRingCat.ofHom ((algebraMap E L).comp j)) ≫
        Spec.map (CommRingCat.ofHom i) = Spec.map (CommRingCat.ofHom g) ≫
          Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫ Spec.map (CommRingCat.ofHom j₀)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hRing]
  obtain ⟨J, _, _, hClosed⟩ := exists_fixed_completedProperCoefficientSquares (L := L) i j hi c
  obtain ⟨P, hP, _, hGeneric⟩ := exists_properGenericCoefficientProjection c b aη η g hBase
  refine ⟨J, P, hP, ?_⟩
  intro σ
  obtain ⟨t, τ, α, ht, hτ, hρ, hα, hCoeff⟩ := hActions σ
  obtain ⟨D, Dη, Dₛ, hD, hDη, hDη', hDₛ, hDₛ'⟩ := hClosed t τ α (ρ σ) ht hτ hα hρ
  have hComp : Dη.hom ≫ pullback.fst f η ≫ pullback.snd b c =
      pullback.fst f η ≫ pullback.snd b c := by
    rw [← Category.assoc Dη.hom, hDη, Category.assoc, hD]
  exact ⟨D, Dη, Dₛ, hDη, hDₛ, hGeneric Dη α σ hDη' hComp hCoeff, hDₛ'⟩

end AnabelianGeometry.WeightFiltration
