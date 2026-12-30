/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedFrobeniusSquares

/-! # The descended completed generic open and its original projection -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The completed generic open has a literal descended presentation and an
equivariant Cartesian projection to the original geometric generic open. -/
theorem exists_originalCompletedGenericCharts
    {A R F E K L : Type} [CommRing A] [CommRing R]
    [Field F] [Field E] [Field K] [Field L]
    [Algebra A F] [Algebra F K] [Algebra R E] [Algebra E L] [Algebra R L]
    [Algebra K L] [IsScalarTower R E L]
    (b₀ : A →+* R)
    (hη : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom b₀) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F)
    {C X : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData)
    (g : X ⟶ Spec (.of F)) (u : X ⟶ (I.supportComplement : Scheme))
    (hu : IsPullback g u (Spec.algebraMap A F) (I.supportComplement.ι ≫ c)) :
    let b := Spec.map (CommRingCat.ofHom b₀)
    let d := pullback.snd c b
    let Q := (I.comap (pullback.fst c b)).supportComplement
    let q := Q.ι ≫ d
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let bRL := Spec.algebraMap R L
    let cE := pullback.snd d bRE
    let i := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE d Q.ι ≫
      (pullbackSymmetry bRE d).hom
    let W := pullback bEL (i ≫ cE)
    let a := pullback.snd bEL (i ≫ cE) ≫ pullback.fst q bRE
    let w := pullback.fst bEL (i ≫ cE)
    let V := pullback (Spec.algebraMap F K) g
    let hRL : bRL = bEL ≫ bRE := by
      change Spec.map (CommRingCat.ofHom (algebraMap R L)) =
        Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R E))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    ∃ (J : W ≅ pullback bRL q) (P : W ⟶ V)
      (v : (Q : Scheme) ⟶ (I.supportComplement : Scheme)),
      IsPullback q v b (I.supportComplement.ι ≫ c) ∧
      Q.ι ≫ pullback.fst c b = v ≫ I.supportComplement.ι ∧
      a = J.hom ≫ pullback.snd bRL q ∧ J.hom ≫ pullback.fst bRL q = w ∧
      a ≫ Q.ι = descendedOpenEtaInclusion d bRE bRL hRL i ≫ pullback.fst d bRL ∧
      IsPullback w P (Spec.algebraMap K L) (pullback.fst (Spec.algebraMap F K) g) ∧
      P ≫ pullback.snd (Spec.algebraMap F K) g ≫ u = a ≫ v ∧
      ∀ (ρ : Gal(L/E)) (γ : Gal(K/F)),
        (∀ z : K, ρ (algebraMap K L z) = algebraMap K L (γ z)) →
        (coefficientBaseChangeIso E L (i ≫ cE) ρ).hom ≫ P =
          P ≫ (coefficientBaseChangeIso F K g γ).hom := by
  intro b d Q q bRE bEL bRL cE i W a w V hRL
  obtain ⟨_, _, v, hPull, _, _, _, hv, _, _⟩ :=
    exists_markedOpen_relativeCoefficientPullback c b I (Iso.refl _) (Category.id_comp b)
  obtain ⟨J, hJ, hJBase, hOpen⟩ := exists_descendedOpenGeometricIso_over_original d Q hRL
  obtain ⟨P, hP, hPBase, _, hAct⟩ :=
    exists_originalDescendedOpenProjection_with_coefficientActions (E := E)
      d Q (I.supportComplement.ι ≫ c) b v hPull (Spec.algebraMap A F) hη g u hu
  exact ⟨J, P, v, hPull, hv.symm, hJ.symm, hJBase, hOpen, hP, hPBase, hAct⟩

end AnabelianGeometry.WeightFiltration
