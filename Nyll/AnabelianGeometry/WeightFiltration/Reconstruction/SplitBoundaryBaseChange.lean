/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NumberFieldPrimeResidueModel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SplitBoundaryFiniteEtale
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimension
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RelativeMarkedFibreBoundary
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Base change of the original split boundary -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

/-- The pullback section cuts out the full inverse image of the original
section, also on points whose residue fields increase under base change. -/
theorem baseChangeBoundarySection_range
    {B B' X : Scheme} (f : X ⟶ B) (b : B' ⟶ B)
    (s : B ⟶ X) (hs : s ≫ f = 𝟙 B) :
    Set.range (baseChangeBoundarySection f b s hs) =
      (pullback.fst f b) ⁻¹' Set.range s := by
  let q := baseChangeBoundarySection f b s hs
  have h₁ : q ≫ pullback.fst f b = b ≫ s := baseChangeBoundarySection_fst f b s hs
  have h₂ : q ≫ pullback.snd f b = 𝟙 _ := baseChangeBoundarySection_snd f b s hs
  have h₀ : IsPullback (q ≫ pullback.snd f b) b b (s ≫ f) := by
    rw [h₂, hs]
    exact IsPullback.of_id_fst
  have h := h₀.of_right h₁ (IsPullback.of_hasPullback f b).flip
  change Set.range q = _
  rw [← Scheme.Pullback.range_fst (pullback.fst f b) s, ← h.isoPullback_hom_fst]
  apply Set.Subset.antisymm
  · rintro x ⟨v, rfl⟩
    exact ⟨h.isoPullback.hom v, rfl⟩
  · rintro x ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := h.isoPullback.hom.homeomorph.surjective v
    exact ⟨u, congrArg (pullback.fst (pullback.fst f b) s) hu⟩

/-- The pullback of a split marked boundary has exactly the base-changed
sections as support and remains finite étale over the base. -/
theorem splitBoundary_comap
    {B B' X : Scheme} (f : X ⟶ B) (b : B' ⟶ B) (I : X.IdealSheafData)
    [IsFiniteEtale (I.subschemeι ≫ f)]
    {ι : Type} (s : ι → (B ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 B)
    (hI : (I.support : Set X) = ⋃ i, Set.range (s i)) :
    let a := pullback.fst f b
    let f' := pullback.snd f b
    let J := I.comap a
    IsFiniteEtale (J.subschemeι ≫ f') ∧
      (J.support : Set (↥(pullback f b : Scheme))) =
        ⋃ i, Set.range (baseChangeBoundarySection f b (s i) (hs i)) := by
  intro a f' J
  let e := I.comapIso a
  have hcomp : J.subschemeι = e.hom ≫ pullback.fst a I.subschemeι :=
    (I.comapIso_hom_fst a).symm
  have h₁ : IsPullback J.subschemeι (e.hom ≫ pullback.snd a I.subschemeι) a I.subschemeι := by
    rw [hcomp]
    exact (IsPullback.of_vert_isIso (snd := e.hom)
      (show CommSq (e.hom ≫ pullback.fst a I.subschemeι) e.hom (𝟙 _) (pullback.fst a I.subschemeι)
        from ⟨by rw [Category.comp_id]⟩)).paste_vert
      (IsPullback.of_hasPullback a I.subschemeι)
  have h₂ : IsPullback f' a b f := (IsPullback.of_hasPullback f b).flip
  have h := h₁.paste_horiz h₂
  refine ⟨MorphismProperty.of_isPullback (P := @IsFiniteEtale) h.flip inferInstance, ?_⟩
  change ((I.comap a).support : Set (↥(pullback f b : Scheme))) = _
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, hI,
    Set.preimage_iUnion]
  exact congrArg (fun q : ι → Set (↥(pullback f b : Scheme)) => ⋃ i, q i)
    (funext fun i => (baseChangeBoundarySection_range f b (s i) (hs i)).symm)

/-- Base change preserves disjointness of the ranges of the marked sections. -/
theorem disjoint_baseChangeBoundarySections
    {X B B' : Scheme} (f : X ⟶ B) (b : B' ⟶ B)
    {ι : Type} (s : ι → (B ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 B)
    (hinj : ∀ z : B, Function.Injective (fun i => s i z)) :
    ∀ i j, i ≠ j → Disjoint
      (Set.range (baseChangeBoundarySection f b (s i) (hs i)))
      (Set.range (baseChangeBoundarySection f b (s j) (hs j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  let u (m : ι) := baseChangeBoundarySection f b (s m) (hs m)
  obtain ⟨y, hy⟩ := hxi
  obtain ⟨z, hz⟩ := hxj
  have h₁ (m : ι) (w : B') : pullback.snd f b (u m w) = w :=
    congrArg (fun l : B' ⟶ B' => l w) (baseChangeBoundarySection_snd f b (s m) (hs m))
  have h₂ (m : ι) (w : B') : pullback.fst f b (u m w) = s m (b w) :=
    congrArg (fun l : B' ⟶ X => l w) (baseChangeBoundarySection_fst f b (s m) (hs m))
  have he : u i y = u j z := hy.trans hz.symm
  have harg : y = z := (h₁ i y).symm.trans
    ((congrArg (pullback.snd f b) he).trans (h₁ j z))
  subst z
  exact hij (hinj (b y) ((h₂ i y).symm.trans ((congrArg (pullback.fst f b) he).trans (h₂ j y))))

/-- The complement of a split marked boundary contains the generic point
of each smooth proper integral curve over a field. -/
theorem genericPoint_not_mem_splitBoundary
    {k : Type} [Field k] {X : Scheme} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    {ι : Type} (s : ι → (Spec (.of k) ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 _) :
    genericPoint X ∉ ⋃ i, Set.range (s i) := by
  intro h
  obtain ⟨m, hη⟩ := Set.mem_iUnion.mp h
  let _ : IsClosedImmersion (s m ≫ f) := by
    rw [hs m]
    infer_instance
  let _ : IsClosedImmersion (s m) := IsClosedImmersion.of_comp (s m) f
  have hc : IsClosed (Set.range (s m)) := (s m).isClosedEmbedding.isClosed_range
  have hEq : Set.range (s m) = {genericPoint X} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hη
      simpa only [Set.mem_singleton_iff, Subsingleton.elim y z] using hz
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hη
  rw [hEq] at hc
  let _ : IsDiscreteValuationRing (X.presheaf.stalk (genericPoint X)) :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed f (genericPoint X) hc
  exact IsDiscreteValuationRing.not_isField (X.presheaf.stalk (genericPoint X))
    (Field.toIsField X.functionField)

/-- The open fibre of the original marked curve remains nonempty
over every field-valued point of the base. -/
theorem nonempty_relativeOpenFibre_of_splitBoundary
    {B X : Scheme} (c : X ⟶ B) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : X.IdealSheafData)
    [IsFiniteEtale (I.subschemeι ≫ c)]
    {ι : Type} (m : ι → (B ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 B)
    (hI : (I.support : Set X) = ⋃ i, Set.range (m i))
    (O : X.Opens) (hO : (O : Set X) = (I.support : Set X)ᶜ)
    {k : Type} [Field k] (s : Spec (.of k) ⟶ B) :
    Nonempty (pullback s (O.ι ≫ c) : Scheme) := by
  let T := Spec (.of k)
  let Y := pullback c s
  let d : Y ⟶ T := pullback.snd c s
  let a : Y ⟶ X := pullback.fst c s
  let J := I.comap a
  let l := coefficientModelMap s c O.ι
  let e := pullbackSymmetry s c
  let q := l ≫ e.hom
  have hq₁ : q ≫ a = pullback.snd s (O.ι ≫ c) ≫ O.ι := by
    change (l ≫ e.hom) ≫ pullback.fst c s = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  have hq₂ : q ≫ d = pullback.fst s (O.ι ≫ c) := by
    change (l ≫ e.hom) ≫ pullback.snd c s = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _
  have hRange := relativeFibreOpen_range_of_projections c O.ι s q hq₁ hq₂
  let _ : IsProper d := inferInstanceAs (IsProper (pullback.snd c s))
  let hd : SmoothOfRelativeDimension 1 d :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback c s) inferInstance
  let _ : Smooth d := hd.smooth
  let _ : GeometricallyConnected d :=
    inferInstanceAs (GeometricallyConnected (pullback.snd c s))
  let _ : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  let _ : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton d
  let w (j : ι) := baseChangeBoundarySection c s (m j) (hm j)
  have hw (j : ι) : w j ≫ d = 𝟙 T := baseChangeBoundarySection_snd c s (m j) (hm j)
  have hη : genericPoint Y ∉ (J.support : Set Y) := by
    rw [(splitBoundary_comap c s I m hm hI).2]
    exact genericPoint_not_mem_splitBoundary d w hw
  have hJ : (J.support : Set Y) = a ⁻¹' (I.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
  have hηRange : genericPoint Y ∈ Set.range q := by
    rw [hRange, Scheme.Opens.range_ι, hO]
    rw [hJ] at hη
    exact hη
  obtain ⟨x, _⟩ := hηRange
  exact ⟨x⟩

end AnabelianGeometry.WeightFiltration
