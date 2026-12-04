/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DescendedOpenGeometricFibreIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedGenericProjection

/-! # The descended geometric open and its original projection -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The local generic open used in specialization is the extension of the
original geometric generic open, with the original marked projection. -/
theorem exists_originalDescendedOpenProjection
    {R E L : Type} [CommRing R] [Field E] [Field L]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    {C : Scheme} (c : C ⟶ Spec (.of R)) (Q : C.Opens)
    {B X D K Y : Scheme} (f : X ⟶ B) (b : Spec (.of R) ⟶ B) (a : (Q : Scheme) ⟶ X)
    (hQ : IsPullback (Q.ι ≫ c) a b f)
    (s : K ⟶ B) (t : D ⟶ K) (v : Spec (.of L) ⟶ D)
    (h : Spec.algebraMap R L ≫ b = v ≫ t ≫ s)
    (g : Y ⟶ K) (p : Y ⟶ X) (hY : IsPullback g p s f) :
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let q := Q.ι ≫ c
    let cE := pullback.snd c bRE
    let iE := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE c Q.ι ≫
      (pullbackSymmetry bRE c).hom
    let W := pullback bEL (iE ≫ cE)
    let w := pullback.fst bEL (iE ≫ cE)
    let l := pullback.snd bEL (iE ≫ cE) ≫ pullback.fst q bRE
    let V := pullback t g
    ∃ P : W ⟶ V, IsPullback w P v (pullback.fst t g) ∧
      P ≫ pullback.snd t g ≫ p = l ≫ a ∧
      ∀ (α : Spec (.of L) ≅ Spec (.of L)) (γ : D ≅ D) (hγ : γ.hom ≫ t = t),
        α.hom ≫ v = v ≫ γ.hom →
        ∀ A : W ≅ W, A.hom ≫ w = w ≫ α.hom → A.hom ≫ l ≫ a = l ≫ a →
          A.hom ≫ P = P ≫ (relativeCoefficientIso t g γ hγ).hom := by
  intro bRE bEL q cE iE W w l V
  have hi : iE ≫ cE = pullback.snd q bRE := by
    change ((pullbackSymmetry (Q.ι ≫ c) bRE).hom ≫ coefficientModelMap bRE c Q.ι ≫
      (pullbackSymmetry bRE c).hom) ≫ pullback.snd c bRE = pullback.snd (Q.ι ≫ c) bRE
    simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst,
      pullbackSymmetry_hom_comp_fst]
  have hE : IsPullback (iE ≫ cE) (pullback.fst q bRE ≫ a) (bRE ≫ b) f := by
    rw [hi]
    exact ((IsPullback.of_hasPullback q bRE).flip).paste_vert hQ
  have hRL : Spec.algebraMap R L = bEL ≫ bRE := by
    change Spec.map (CommRingCat.ofHom (algebraMap R L)) =
      Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R E))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hL : bEL ≫ (bRE ≫ b) = v ≫ t ≫ s := by
    rw [← Category.assoc, ← hRL, h]
  obtain ⟨P, hP, hPa, hAct⟩ :=
    exists_originalCompletedGenericFibreProjection f (bRE ≫ b) s bEL t v hL
      (iE ≫ cE) (pullback.fst q bRE ≫ a) hE g p hY
  refine ⟨P, hP, hPa.trans (Category.assoc _ _ _).symm, ?_⟩
  intro α γ hγ hαγ A hAw hAa
  apply hAct α γ hγ hαγ A hAw
  change A.hom ≫ pullback.snd bEL (iE ≫ cE) ≫ pullback.fst q bRE ≫ a =
    pullback.snd bEL (iE ≫ cE) ≫ pullback.fst q bRE ≫ a
  simpa only [l, Category.assoc] using hAa

/-- The literal descended generic fibre carries the action on the same
relative marked open and completed geometric coefficient field. -/
theorem exists_descendedOpenGeometricCoefficientIso
    {R E L : Type} [CommRing R] [Field E] [Field L]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    {C : Scheme} (c : C ⟶ Spec (.of R)) (Q : C.Opens)
    (h : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E)
    (T : Spec (.of R) ≅ Spec (.of R)) (Tη : Spec (.of L) ≅ Spec (.of L))
    (hTη : Tη.hom ≫ Spec.algebraMap R L = Spec.algebraMap R L ≫ T.hom)
    (F₀ : (Q : Scheme) ≅ Q) (hF₀ : F₀.hom ≫ Q.ι ≫ c = (Q.ι ≫ c) ≫ T.hom) :
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let bRL := Spec.algebraMap R L
    let q := Q.ι ≫ c
    let cE := pullback.snd c bRE
    let iE := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE c Q.ι ≫
      (pullbackSymmetry bRE c).hom
    let W := pullback bEL (iE ≫ cE)
    let a := pullback.snd bEL (iE ≫ cE) ≫ pullback.fst q bRE
    ∃ (J : W ≅ pullback bRL q) (Fη : W ≅ W),
      J.hom ≫ pullback.snd bRL q = a ∧
      J.hom ≫ pullback.fst bRL q = pullback.fst bEL (iE ≫ cE) ∧
      a ≫ Q.ι = descendedOpenEtaInclusion c bRE bRL h iE ≫ pullback.fst c bRL ∧
      Fη.hom ≫ a = a ≫ F₀.hom ∧
      Fη.hom ≫ pullback.fst bEL (iE ≫ cE) = pullback.fst bEL (iE ≫ cE) ≫ Tη.hom := by
  intro bRE bEL bRL q cE iE W a
  obtain ⟨J, hJ₁, hJ₂, hJa⟩ := exists_descendedOpenGeometricIso_over_original c Q h
  let f := pullback.map bRL q bRL q Tη.hom F₀.hom T.hom hTη.symm hF₀.symm
  let _ : IsIso f := by dsimp only [f]; infer_instance
  let F := asIso f
  let Fη := J ≪≫ F ≪≫ J.symm
  have hFη : Fη.hom ≫ J.hom = J.hom ≫ F.hom := by
    simp only [Fη, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hF₁ : F.hom ≫ pullback.fst bRL q = pullback.fst bRL q ≫ Tη.hom :=
    pullback.lift_fst _ _ _
  have hF₂ : F.hom ≫ pullback.snd bRL q = pullback.snd bRL q ≫ F₀.hom :=
    pullback.lift_snd _ _ _
  refine ⟨J, Fη, hJ₁, hJ₂, hJa, ?_, ?_⟩
  · have hJ₁' : J.hom ≫ pullback.snd bRL q = a := hJ₁
    rw [← hJ₁', ← Category.assoc, hFη, Category.assoc, hF₂, ← Category.assoc]
  · rw [← hJ₂, ← Category.assoc, hFη, Category.assoc, hF₁, ← Category.assoc]

end AnabelianGeometry.WeightFiltration
