/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FamilyGeometricFiberCartesian
public import Nyll.SchemeTheory.Divisors.LocalComplement

/-! # The literal generic projection of the completed marked open -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleFundamentalGroups.StrictHenselian

namespace AnabelianGeometry.WeightFiltration

/-- The literal geometric generic open of the fixed completed model maps
by the corresponding extension of geometric coefficients to the original
open. The map retains its projection to the original relative complement. -/
theorem exists_fixed_completedMarkedGenericProjection
    {A R K L : Type} [CommRing A] [CommRing R] [Field K] [Field L]
    [Algebra A K] [Algebra R L] [Algebra K L]
    (i : A →+* R) (h : (algebraMap R L).comp i = (algebraMap K L).comp (algebraMap A K))
    {C : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData) :
    let b := Spec.map (CommRingCat.ofHom i)
    let d := pullback.snd c b
    let O := I.supportComplement
    let Q := (I.comap (pullback.fst c b)).supportComplement
    let f := O.ι ≫ c
    let q := Q.ι ≫ d
    ∀ (a : (Q : Scheme) ⟶ (O : Scheme)), IsPullback q a b f →
    let ηL := Spec.algebraMap R L
    let ηK := Spec.algebraMap A K
    let W := pullback ηL q
    let X := pullback ηK f
    ∃ P : W ⟶ X,
      IsPullback (pullback.fst ηL q) P (Spec.algebraMap K L) (pullback.fst ηK f) ∧
      P ≫ pullback.snd ηK f = pullback.snd ηL q ≫ a := by
  intro b d O Q f q a hq ηL ηK W X
  have hη : ηL ≫ b = Spec.algebraMap K L ≫ ηK := by
    change Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A K))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, h]
  let P := familyGeometricFiberMap f q a b hq.w ηL ηK (algebraMap K L) hη
  refine ⟨P, (familyGeometricFiberMap_isPullback f q a b hq.w
    ηL ηK (algebraMap K L) hη hq.flip).flip, ?_⟩
  exact familyGeometricFiberMap_snd f q a b hq.w ηL ηK (algebraMap K L) hη

end AnabelianGeometry.WeightFiltration
