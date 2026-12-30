/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalDescendedOpenProjection

/-! # The compatible coefficient action on a fixed completed generic fibre -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- A compatible automorphism of the completed valuation ring, completion,
and geometric coefficient field gives the indicated action on the same
literal geometric generic fibre of the relative open. -/
theorem exists_fixed_completedMarkedGenericAction
    {R E L : Type} [CommRing R] [Field E] [Field L]
    [Algebra R E] [Algebra E L] [Algebra R L] [IsScalarTower R E L]
    (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    {C : Scheme} (c : C ⟶ Spec (.of R)) (Q : C.Opens)
    (F₀ : (Q : Scheme) ≅ Q)
    (hF₀ : F₀.hom ≫ Q.ι ≫ c = (Q.ι ≫ c) ≫ Spec.map (CommRingCat.ofHom t.toRingHom)) :
    let bRE := Spec.algebraMap R E
    let bEL := Spec.algebraMap E L
    let q := Q.ι ≫ c
    let cE := pullback.snd c bRE
    let iE := (pullbackSymmetry q bRE).hom ≫ coefficientModelMap bRE c Q.ι ≫
      (pullbackSymmetry bRE c).hom
    let W := pullback bEL (iE ≫ cE)
    let a := pullback.snd bEL (iE ≫ cE) ≫ pullback.fst q bRE
    let w := pullback.fst bEL (iE ≫ cE)
    ∃ Fη : W ≅ W,
      Fη.hom ≫ a = a ≫ F₀.hom ∧
      Fη.hom ≫ w = w ≫ Spec.map (CommRingCat.ofHom α.toRingHom) := by
  intro bRE bEL q cE iE W a w
  have hMap := IsScalarTower.algebraMap_eq R E L
  have hCoeff : α.toRingHom.comp (algebraMap R L) = (algebraMap R L).comp t.toRingHom := by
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
  have hTη : Tη.hom ≫ Spec.algebraMap R L = Spec.algebraMap R L ≫ T.hom := by
    change Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R L)) =
      Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ Spec.map (CommRingCat.ofHom t.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hCoeff]
  have hRL : Spec.algebraMap R L = bEL ≫ bRE := by
    change Spec.map (CommRingCat.ofHom (algebraMap R L)) =
      Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R E))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hMap]
  obtain ⟨_, Fη, _, _, _, hOpen, hCoeff⟩ :=
    exists_descendedOpenGeometricCoefficientIso c Q hRL T Tη hTη F₀ hF₀
  exact ⟨Fη, hOpen, hCoeff⟩

end AnabelianGeometry.WeightFiltration
