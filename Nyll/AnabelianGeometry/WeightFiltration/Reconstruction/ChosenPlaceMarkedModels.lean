/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitMarkedOpenModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedMarkedFibreGeometry

/-! # The same marked models at a chosen coefficient map -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleFundamentalGroups IsLocalRing NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

/-- A chosen coefficient map gives the literal base change of the chosen
integral model, with the original generic marked open as its Cartesian
generic fibre. The curve and its sections are retained by the projection. -/
theorem exists_originalMarkedOpen_after_chosenCoefficientMap
    {T A F : Type} [CommRing T] [CommRing A] [Field F] [Algebra T F] [Algebra A F]
    (ψ : T →+* A) (hψ : (algebraMap A F).comp ψ = algebraMap T F)
    {C Y X : Scheme}
    (c : C ⟶ Spec (.of F)) (f : Y ⟶ Spec (.of T))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : X ⟶ C) [IsOpenImmersion j] (a : C ⟶ Y)
    (ha : IsPullback a c f (Spec.algebraMap T F))
    {ι : Type} [Finite ι] (m : ι → (Spec (.of F) ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hX : (Set.range j)ᶜ = ⋃ i, Set.range (m i))
    (n : ι → (Spec (.of T) ⟶ Y)) (hn : ∀ i, n i ≫ f = 𝟙 _)
    (hN : ∀ z : Spec (.of T), Function.Injective (fun i => n i z))
    (hSec : ∀ i, m i ≫ a = Spec.algebraMap T F ≫ n i) :
    let b := Spec.map (CommRingCat.ofHom ψ)
    let D := Limits.pullback f b
    let d := Limits.pullback.snd f b
    let pr := Limits.pullback.fst f b
    let nA (i : ι) := baseChangeBoundarySection f b (n i) (hn i)
    ∃ (aA : C ⟶ D) (I : D.IdealSheafData) (u : X ⟶ (I.supportComplement : Scheme)),
      IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ GeometricallyConnected d ∧
      aA ≫ pr = a ∧ IsPullback aA c d (Spec.algebraMap A F) ∧
      (∀ z : Spec (.of A), Function.Injective (fun i => nA i z)) ∧
      (∀ i, m i ≫ aA = Spec.algebraMap A F ≫ nA i) ∧
      IsFiniteEtale (I.subschemeι ≫ d) ∧ (I.support : Set D) = ⋃ i, Set.range (nA i) ∧
      u ≫ I.supportComplement.ι = j ≫ aA ∧
      IsPullback (j ≫ c) u (Spec.algebraMap A F) (I.supportComplement.ι ≫ d) := by
  intro b D d pr nA
  let bAF := Spec.algebraMap A F
  let bTF := Spec.algebraMap T F
  have hb : bAF ≫ b = bTF := by
    change Spec.map (CommRingCat.ofHom (algebraMap A F)) ≫ Spec.map (CommRingCat.ofHom ψ) =
      Spec.map (CommRingCat.ofHom (algebraMap T F))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  have hComm : a ≫ f = (c ≫ bAF) ≫ b :=
    ha.w.trans ((congrArg (c ≫ ·) hb.symm).trans (Category.assoc c bAF b).symm)
  let aA : C ⟶ D := Limits.pullback.lift a (c ≫ bAF) hComm
  have h₁ : aA ≫ pr = a := Limits.pullback.lift_fst _ _ _
  have h₂ : aA ≫ d = c ≫ bAF := Limits.pullback.lift_snd _ _ _
  have hCart : IsPullback aA c d bAF := by
    refine IsPullback.of_right (h₁₂ := pr) (v₁₃ := f) (h₂₂ := b) ?_ h₂
      (IsPullback.of_hasPullback f b)
    rw [h₁, hb]
    exact ha
  have hnA (i : ι) : nA i ≫ d = 𝟙 _ := baseChangeBoundarySection_snd f b (n i) (hn i)
  have hMarks (i : ι) : m i ≫ aA = bAF ≫ nA i := by
    apply Limits.pullback.hom_ext
    · change (m i ≫ aA) ≫ pr = (bAF ≫ nA i) ≫ pr
      rw [Category.assoc, h₁, hSec, Category.assoc, baseChangeBoundarySection_fst,
        ← Category.assoc, hb]
    · change (m i ≫ aA) ≫ d = (bAF ≫ nA i) ≫ d
      rw [Category.assoc, h₂, ← Category.assoc, hm, Category.id_comp, Category.assoc, hnA,
        Category.comp_id]
  have hNA (z : Spec (.of A)) : Function.Injective (fun i => nA i z) := by
    intro i j he
    have hProj (i : ι) : pr (nA i z) = n i (b z) :=
      congrArg (fun l : Spec (.of A) ⟶ Y => l z) (baseChangeBoundarySection_fst f b (n i) (hn i))
    exact hN (b z) ((hProj i).symm.trans ((congrArg (fun x : D => pr x) he).trans (hProj j)))
  let _ : IsProper d := inferInstanceAs (IsProper (Limits.pullback.snd f b))
  let _ : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback f b) inferInstance
  let _ : GeometricallyConnected d :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd f b))
  obtain ⟨I, u, hFin, hI, hu, huCart⟩ :=
    exists_splitMarkedOpenModel c d j aA hCart m hm hX nA hnA hNA hMarks
  exact ⟨aA, I, u, inferInstance, inferInstance, inferInstance, h₁, hCart, hNA, hMarks,
    hFin, hI, hu, huCart⟩

end AnabelianGeometry.WeightFiltration
