/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryBaseChange
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedOpenRelativeCoefficient

/-! # The original open of a split marked proper model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The split marked proper model has an open model whose actual generic
fibre is the original open of the pointed curve. -/
theorem exists_splitMarkedOpenModel
    {A k : Type} [CommRing A] [Field k] [Algebra A k]
    {C Y X : Scheme} (c : C ⟶ Spec (.of k)) (f : Y ⟶ Spec (.of A))
    [IsSeparated f] (j : X ⟶ C) [IsOpenImmersion j] (a : C ⟶ Y)
    (ha : IsPullback a c f (Spec.algebraMap A k))
    {T : Type} [Finite T] (m : T → (Spec (.of k) ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hX : (Set.range j)ᶜ = ⋃ i, Set.range (m i))
    (n : T → (Spec (.of A) ⟶ Y)) (hn : ∀ i, n i ≫ f = 𝟙 _)
    (hN : ∀ z : Spec (.of A), Function.Injective (fun i => n i z))
    (hSec : ∀ i, m i ≫ a = Spec.algebraMap A k ≫ n i) :
    ∃ (I : Y.IdealSheafData) (u : X ⟶ (I.supportComplement : Scheme)),
      IsFiniteEtale (I.subschemeι ≫ f) ∧ (I.support : Set Y) = ⋃ i, Set.range (n i) ∧
      u ≫ I.supportComplement.ι = j ≫ a ∧
      IsPullback (j ≫ c) u (Spec.algebraMap A k) (I.supportComplement.ι ≫ f) := by
  let b := Spec.algebraMap A k
  obtain ⟨I, hFin, hI⟩ := exists_splitBoundaryIdealSheaf f n hn hN
  let e := ha.isoPullback
  have hf : e.hom ≫ pullback.fst f b = a := ha.isoPullback_hom_fst
  have hb : e.hom ≫ pullback.snd f b = c := ha.isoPullback_hom_snd
  have hMarks (i : T) : Set.range (m i) = a ⁻¹' Set.range (n i) := by
    let r := baseChangeBoundarySection f b (n i) (hn i)
    have he : m i ≫ e.hom = r := by
      apply pullback.hom_ext
      · rw [Category.assoc, hf, hSec]
        exact (baseChangeBoundarySection_fst f b (n i) (hn i)).symm
      · rw [Category.assoc, hb, hm]
        exact (baseChangeBoundarySection_snd f b (n i) (hn i)).symm
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨b x, (congrArg (fun l : Spec (.of k) ⟶ Y => l x) (hSec i)).symm⟩
    · intro hz
      have hz' : e.hom z ∈ Set.range r := by
        rw [baseChangeBoundarySection_range f b (n i) (hn i)]
        change pullback.fst f b (e.hom z) ∈ Set.range (n i)
        rw [show pullback.fst f b (e.hom z) = a z from
          congrArg (fun l : C ⟶ Y => l z) hf]
        exact hz
      obtain ⟨x, hx⟩ := hz'
      exact ⟨x, e.hom.homeomorph.injective
        ((congrArg (fun l : Spec (.of k) ⟶ pullback f b => l x) he).trans hx)⟩
  let O := I.supportComplement
  have hRange : Set.range j = a ⁻¹' Set.range O.ι := by
    rw [← compl_compl (Set.range j), hX, Scheme.Opens.range_ι]
    change (⋃ i, Set.range (m i))ᶜ = a ⁻¹' (I.support : Set Y)ᶜ
    rw [hI, Set.preimage_compl, Set.preimage_iUnion]
    exact congrArg (fun Q : Set C => Qᶜ)
      (congrArg (fun Q : T → Set C => ⋃ i, Q i) (funext hMarks))
  let l := pullback.fst a O.ι
  have hl : Set.range j = Set.range l := hRange.trans (Scheme.Pullback.range_fst a O.ι).symm
  let J := IsOpenImmersion.isoOfRangeEq j l hl
  have hj : J.hom ≫ l = j := IsOpenImmersion.isoOfRangeEq_hom_fac j l hl
  let u := J.hom ≫ pullback.snd a O.ι
  have hComm : j ≫ a = u ≫ O.ι := by
    change j ≫ a = (J.hom ≫ pullback.snd a O.ι) ≫ O.ι
    rw [← hj, Category.assoc, Category.assoc, pullback.condition]
  have hP : IsPullback j u a O.ι := IsPullback.of_iso_pullback ⟨hComm⟩ J hj rfl
  exact ⟨I, u, hFin, hI, hComm.symm, hP.paste_horiz ha.flip⟩

/-- When the model is over the original valuation ring, its generic open
has the literal original structure and marking without a further base change. -/
theorem exists_splitMarkedOpenModel_of_splitMarkedProperCurveModel
    {A k : Type} [CommRing A] [Field k] [Algebra A k]
    {C X : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C) [IsOpenImmersion j]
    {T : Type} [Finite T] (m : T → (Spec (.of k) ⟶ C)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hX : (Set.range j)ᶜ = ⋃ i, Set.range (m i))
    (hModel : HasSplitMarkedProperCurveModel (L := k) (R := A) c m hm) :
    let b := Spec.algebraMap A k
    ∃ (Y : Scheme) (f : Y ⟶ Spec (.of A)) (a : C ⟶ Y)
      (n : T → (Spec (.of A) ⟶ Y)) (I : Y.IdealSheafData)
      (u : X ⟶ (I.supportComplement : Scheme)),
      IsProper f ∧ SmoothOfRelativeDimension 1 f ∧ GeometricallyConnected f ∧
      IsPullback a c f b ∧
      (∀ i, n i ≫ f = 𝟙 _) ∧ (∀ z : Spec (.of A), Function.Injective (fun i => n i z)) ∧
      (∀ i, m i ≫ a = b ≫ n i) ∧
      IsFiniteEtale (I.subschemeι ≫ f) ∧ (I.support : Set Y) = ⋃ i, Set.range (n i) ∧
      u ≫ I.supportComplement.ι = j ≫ a ∧
      IsPullback (j ≫ c) u b (I.supportComplement.ι ≫ f) := by
  intro b
  obtain ⟨Y, f, a₀, hProper, hSmooth, hConn, hY, n, hn, hN, hGen⟩ := hModel
  let b₀ := Spec.algebraMap k k
  have hb₀ : b₀ = 𝟙 (Spec (.of k)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hc : IsPullback (𝟙 C) c c b₀ := by
    rw [hb₀]
    exact IsPullback.of_id_fst
  let E := hc.isoPullback
  let a := E.hom ≫ a₀
  have hE₁ : E.hom ≫ pullback.fst c b₀ = 𝟙 C := hc.isoPullback_hom_fst
  have hE₂ : E.hom ≫ pullback.snd c b₀ = c := hc.isoPullback_hom_snd
  have hw : a ≫ f = c ≫ b := by
    change (E.hom ≫ a₀) ≫ f = c ≫ b
    rw [Category.assoc, hY.w, ← Category.assoc, hE₂]
  let J := E ≪≫ hY.isoPullback
  have h1 : J.hom ≫ pullback.fst f b = a := by
    change (E.hom ≫ hY.isoPullback.hom) ≫ pullback.fst f b = E.hom ≫ a₀
    have h : hY.isoPullback.hom ≫ pullback.fst f b = a₀ := hY.isoPullback_hom_fst
    rw [Category.assoc, h]
  have h2 : J.hom ≫ pullback.snd f b = c := by
    change (E.hom ≫ hY.isoPullback.hom) ≫ pullback.snd f b = c
    have h : hY.isoPullback.hom ≫ pullback.snd f b = pullback.snd c b₀ :=
      hY.isoPullback_hom_snd
    rw [Category.assoc, h, hE₂]
  have hP := IsPullback.of_iso_pullback ⟨hw⟩ J h1 h2
  have hSec (i : T) : m i ≫ a = b ≫ n i := by
    have he : m i ≫ E.hom = baseChangeBoundarySection c b₀ (m i) (hm i) := by
      apply pullback.hom_ext
      · rw [Category.assoc, hE₁, Category.comp_id, baseChangeBoundarySection_fst,
          hb₀, Category.id_comp]
      · rw [Category.assoc, hE₂, hm, baseChangeBoundarySection_snd]
    change m i ≫ E.hom ≫ a₀ = b ≫ n i
    rw [← Category.assoc, he]
    exact hGen i
  let _ : IsProper f := hProper
  obtain ⟨I, u, hFin, hI, hu, hU⟩ := exists_splitMarkedOpenModel c f j a hP m hm hX n hn hN hSec
  exact ⟨Y, f, a, n, I, u, hProper, hSmooth, hConn, hP, hn, hN, hSec, hFin, hI, hu, hU⟩

end AnabelianGeometry.WeightFiltration
