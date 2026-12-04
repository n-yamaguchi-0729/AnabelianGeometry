/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso

/-! # Coefficient actions on the literal geometric generic fibre -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- Compatible ring and field actions lift to the literal geometric generic
fibre and retain the actual projections to the relative open and coefficient. -/
theorem exists_fixed_completedLiteralGenericAction
    {R E L : Type} [CommRing R] [Field E] [Field L]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    {Q : Scheme} (q : Q ⟶ Spec (.of R)) (F₀ : Q ≅ Q)
    (hF₀ : F₀.hom ≫ q = q ≫ Spec.map (CommRingCat.ofHom t.toRingHom)) :
    let η := Spec.algebraMap R L
    ∃ Fη : pullback η q ≅ pullback η q,
      Fη.hom ≫ pullback.snd η q = pullback.snd η q ≫ F₀.hom ∧
      Fη.hom ≫ pullback.fst η q =
        pullback.fst η q ≫ Spec.map (CommRingCat.ofHom α.toRingHom) := by
  intro η
  have hMap := IsScalarTower.algebraMap_eq R E L
  have hCoeff : α.toRingHom.comp (algebraMap R L) =
      (algebraMap R L).comp t.toRingHom := by
    calc
      α.toRingHom.comp (algebraMap R L) =
          (α.toRingHom.comp (algebraMap E L)).comp (algebraMap R E) := by
        rw [hMap, RingHom.comp_assoc]
      _ = (algebraMap E L).comp (τ.toRingHom.comp (algebraMap R E)) := by
        rw [hα, RingHom.comp_assoc]
      _ = (algebraMap R L).comp t.toRingHom := by
        rw [hτ, ← RingHom.comp_assoc, ← hMap]
  let T := Scheme.Spec.mapIso t.toCommRingCatIso.op
  let Tη := Scheme.Spec.mapIso α.toCommRingCatIso.op
  have hTη : Tη.hom ≫ η = η ≫ T.hom := by
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R L)) =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫
        Spec.map (CommRingCat.ofHom t.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hCoeff]
  let F := pullback.map η q η q Tη.hom F₀.hom T.hom hTη.symm hF₀.symm
  let : IsIso Tη.hom := Iso.isIso_hom Tη
  let : IsIso T.hom := Iso.isIso_hom T
  let : IsIso F₀.hom := Iso.isIso_hom F₀
  let : IsIso F := pullback.map_isIso η q η q Tη.hom F₀.hom T.hom hTη.symm hF₀.symm
  exact ⟨asIso F, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩

/-- The coefficient action on the completed geometric generic fibre descends
along its specified original projection, preserving the original Galois label. -/
theorem completedLiteralGenericAction_comp_originalProjection
    {R k K L : Type} [CommRing R] [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra K L] [Algebra R L]
    {Q X O : Scheme} (q : Q ⟶ Spec (.of R)) (f : X ⟶ Spec (.of k))
    (a : Q ⟶ O) (m : X ⟶ O) [Mono m] :
    let η := Spec.algebraMap R L
    let β := Spec.algebraMap k K
    let W := pullback η q
    let V := pullback β f
    ∀ (P : W ⟶ V),
      P ≫ pullback.fst β f = pullback.fst η q ≫ Spec.algebraMap K L →
      P ≫ pullback.snd β f ≫ m = pullback.snd η q ≫ a →
    ∀ (F₀ : Q ≅ Q) (Fη : W ≅ W) (σ : Gal(K/k)) (α : L ≃+* L),
      α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σ.toRingHom →
      F₀.hom ≫ a = a →
      Fη.hom ≫ pullback.snd η q = pullback.snd η q ≫ F₀.hom →
      Fη.hom ≫ pullback.fst η q =
        pullback.fst η q ≫ Spec.map (CommRingCat.ofHom α.toRingHom) →
      Fη.hom ≫ P = P ≫ (coefficientBaseChangeIso k K f σ).hom := by
  intro η β W V P hP₁ hP₂ F₀ Fη σ α hασ hF₀ hFη₂ hFη₁
  have hσ : Spec.map (CommRingCat.ofHom α.toRingHom) ≫ Spec.algebraMap K L =
      Spec.algebraMap K L ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hασ]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, coefficientBaseChangeIso_hom_fst,
      ← Category.assoc P, hP₁, ← Category.assoc Fη.hom, hFη₁]
    simp only [Category.assoc, hσ]
  · rw [Category.assoc, Category.assoc, coefficientBaseChangeIso_hom_snd]
    apply (cancel_mono m).mp
    change (Fη.hom ≫ P ≫ pullback.snd β f) ≫ m = (P ≫ pullback.snd β f) ≫ m
    calc
      (Fη.hom ≫ P ≫ pullback.snd β f) ≫ m =
          Fη.hom ≫ (P ≫ pullback.snd β f ≫ m) := by
        simp only [Category.assoc]
      _ = Fη.hom ≫ (pullback.snd η q ≫ a) := congrArg (Fη.hom ≫ ·) hP₂
      _ = (pullback.snd η q ≫ F₀.hom) ≫ a := by rw [← Category.assoc, hFη₂]
      _ = pullback.snd η q ≫ a := by rw [Category.assoc, hF₀]
      _ = (P ≫ pullback.snd β f) ≫ m := hP₂.symm.trans (Category.assoc _ _ _).symm

end AnabelianGeometry.WeightFiltration
