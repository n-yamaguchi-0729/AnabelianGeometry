/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The original geometric fibre across the common split coefficient field -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The geometric fibre of the split model is the original geometric fibre.
The comparison commutes with the original restrictions of all automorphisms
fixing the split coefficient field. -/
theorem exists_originalGeometricFibreIso_of_splitField
    {k F K : Type} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of F)) (p : Y ⟶ X)
    (hY : IsPullback g p (Spec.algebraMap k F) f) :
    let t := Spec.algebraMap F K
    let b := Spec.algebraMap k K
    ∃ E : pullback t g ≅ pullback b f,
      E.hom ≫ pullback.fst b f = pullback.fst t g ∧
      E.hom ≫ pullback.snd b f = pullback.snd t g ≫ p ∧
      ∀ σ : Gal(K/F), (coefficientBaseChangeIso F K g σ).hom ≫ E.hom =
        E.hom ≫ (coefficientBaseChangeIso k K f (σ.restrictScalars k)).hom := by
  intro t b
  have hTower : t ≫ Spec.algebraMap k F = b := by
    change Spec.map (CommRingCat.ofHom (algebraMap F K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k F)) = Spec.map (CommRingCat.ofHom (algebraMap k K))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h : IsPullback (pullback.fst t g) (pullback.snd t g ≫ p) b f :=
    hTower ▸ (IsPullback.of_hasPullback t g).paste_vert hY
  let E := h.isoPullback
  have hFst : E.hom ≫ pullback.fst b f = pullback.fst t g := h.isoPullback_hom_fst
  have hSnd : E.hom ≫ pullback.snd b f = pullback.snd t g ≫ p := h.isoPullback_hom_snd
  refine ⟨E, hFst, hSnd, fun σ => ?_⟩
  let A := (coefficientBaseChangeIso F K g σ).hom
  let B := (coefficientBaseChangeIso k K f (σ.restrictScalars k)).hom
  change A ≫ E.hom = E.hom ≫ B
  apply pullback.hom_ext
  · rw [Category.assoc A, hFst, Category.assoc E.hom,
      coefficientBaseChangeIso_hom_fst k K f, ← Category.assoc E.hom, hFst]
    exact coefficientBaseChangeIso_hom_fst F K g σ
  · rw [Category.assoc A, hSnd, Category.assoc E.hom, coefficientBaseChangeIso_hom_snd k K f, hSnd,
      ← Category.assoc A, coefficientBaseChangeIso_hom_snd F K g]

/-- A local geometric projection through an intermediate split curve is
Cartesian over the literal original curve, with both the Frobenius and
inertia actions carried by the same projection. -/
theorem exists_originalGeometricProjection_of_splitProjection
    {k F K L : Type} [Field k] [Field F] [Field K] [Field L]
    [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra K L]
    {X Y W : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of F)) (p : Y ⟶ X)
    (hY : IsPullback g p (Spec.algebraMap k F) f)
    (w : W ⟶ Spec (.of L)) (P : W ⟶ pullback (Spec.algebraMap F K) g)
    (hP : IsPullback w P (Spec.algebraMap K L) (pullback.fst (Spec.algebraMap F K) g)) :
    let b := Spec.algebraMap k K
    ∃ P₀ : W ⟶ pullback b f,
      IsPullback w P₀ (Spec.algebraMap K L) (pullback.fst b f) ∧
      P₀ ≫ pullback.snd b f = P ≫ pullback.snd (Spec.algebraMap F K) g ≫ p ∧
      ∀ (a : W ⟶ W) (σ : Gal(K/F)),
        a ≫ P = P ≫ (coefficientBaseChangeIso F K g σ).hom →
        a ≫ P₀ = P₀ ≫ (coefficientBaseChangeIso k K f (σ.restrictScalars k)).hom := by
  intro b
  obtain ⟨E, hFst, hSnd, hComp⟩ := exists_originalGeometricFibreIso_of_splitField (K := K) f g p hY
  refine ⟨P ≫ E.hom, ?_, ?_, ?_⟩
  · exact hP.of_iso (Iso.refl _) (Iso.refl _) E (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (Category.id_comp _).symm
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      ((Category.comp_id _).trans hFst.symm)
  · rw [Category.assoc, hSnd]
  · intro a σ h
    rw [← Category.assoc a, h, Category.assoc, hComp, ← Category.assoc]

end AnabelianGeometry.WeightFiltration
