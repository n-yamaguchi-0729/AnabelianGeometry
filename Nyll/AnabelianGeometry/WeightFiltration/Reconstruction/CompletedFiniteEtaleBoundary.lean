/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianBoundarySections
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Splitting the literal geometric boundary after strict base change -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups.Kummer

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The finite étale boundary of the strict model has the union of the
ranges of its actual disjoint sections as its exact support. -/
theorem exists_finiteEtaleBoundarySections_of_strictHenselian
    {S : Type u} [CommRing S] [HenselianLocalRing S]
    [IsSepClosed (IsLocalRing.ResidueField S)]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of S)) (I : X.IdealSheafData)
    [IsFiniteEtale (I.subschemeι ≫ f)] :
    ∃ (T : Type u) (_ : Finite T) (m : T → (Spec (.of S) ⟶ X)),
      (∀ t, m t ≫ f = 𝟙 _) ∧
      (I.support : Set X) = ⋃ t, Set.range (m t) ∧
      (∀ t v, t ≠ v → Disjoint (Set.range (m t)) (Set.range (m v))) ∧
      (Nonempty T ↔ Nonempty I.subscheme) := by
  obtain ⟨T, hT, v, hv, hd, hRange⟩ :=
    exists_finite_sections_of_finiteEtale_strictHenselian (I.subschemeι ≫ f)
  let m (t : T) := v t ≫ I.subschemeι
  refine ⟨T, hT, m, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (Category.assoc _ _ _).trans (hv t).2
  · rw [← I.range_subschemeι]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ ⋃ t, Set.range (v t) := hRange.symm ▸ Set.mem_univ x
      obtain ⟨t, y, hy⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨t, y, congrArg I.subschemeι hy⟩
    · intro hz
      obtain ⟨t, y, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨v t y, rfl⟩
  · intro t w htw
    apply Set.disjoint_left.mpr
    rintro z ⟨a, ha⟩ ⟨b, hb⟩
    have hab : v t a = v w b := I.subschemeι.isClosedEmbedding.injective (ha.trans hb.symm)
    exact (Set.disjoint_left.mp (hd t w htw)) (Set.mem_range_self a) ⟨b, hab.symm⟩
  · constructor
    · rintro ⟨t⟩
      exact ⟨v t (IsLocalRing.closedPoint S)⟩
    · rintro ⟨z⟩
      have hz : z ∈ ⋃ t, Set.range (v t) := hRange.symm ▸ Set.mem_univ z
      obtain ⟨t, _⟩ := Set.mem_iUnion.mp hz
      exact ⟨t⟩

/-- The actual boundary subscheme of the pullback is the base change of
the original boundary subscheme over the base. -/
theorem isPullback_comapBoundary_baseChange
    {B B' X : Scheme.{u}} (f : X ⟶ B) (b : B' ⟶ B) (I : X.IdealSheafData) :
    let a := pullback.fst f b
    let f' := pullback.snd f b
    let J := I.comap a
    IsPullback ((I.comapIso a).hom ≫ pullback.snd a I.subschemeι)
      (J.subschemeι ≫ f') (I.subschemeι ≫ f) b := by
  intro a f' J
  let e := I.comapIso a
  have he : J.subschemeι = e.hom ≫ pullback.fst a I.subschemeι :=
    (I.comapIso_hom_fst a).symm
  have hCart : IsPullback J.subschemeι (e.hom ≫ pullback.snd a I.subschemeι) a I.subschemeι := by
    rw [he]
    exact (IsPullback.of_vert_isIso (snd := e.hom)
      (show CommSq (e.hom ≫ pullback.fst a I.subschemeι) e.hom (𝟙 _) (pullback.fst a I.subschemeι)
        from ⟨(Category.id_comp _).symm⟩)).paste_vert
      (IsPullback.of_hasPullback a I.subschemeι)
  have hBase : IsPullback f' a b f := (IsPullback.of_hasPullback f b).flip
  exact (hCart.paste_horiz hBase).flip

/-- A nonempty finite étale boundary over an integral affine base remains
nonempty after the indicated base change. -/
theorem nonempty_comapBoundary_of_nonempty
    {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Nontrivial S]
    (i : R →+* S) {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (I : X.IdealSheafData)
    [IsFiniteEtale (I.subschemeι ≫ f)] [Nonempty I.subscheme] :
    Nonempty (I.comap (pullback.fst f (Spec.map (CommRingCat.ofHom i)))).subscheme := by
  let b := Spec.map (CommRingCat.ofHom i)
  let a := pullback.fst f b
  let J := I.comap a
  let f₀ := I.subschemeι ≫ f
  let : IsFiniteEtale f₀ := inferInstance
  have hRange : Set.range f₀ = Set.univ :=
    IsClopen.eq_univ ⟨f₀.isClosedMap.isClosed_range, f₀.isOpenMap.isOpen_range⟩
      (Set.range_nonempty f₀)
  let : Surjective f₀ := ⟨Set.range_eq_univ.mp hRange⟩
  let g := J.subschemeι ≫ pullback.snd f b
  let : Surjective g := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_comapBoundary_baseChange f b I) inferInstance
  obtain ⟨y, _⟩ := g.surjective (Classical.choice (inferInstance : Nonempty (Spec (.of S))))
  exact ⟨y⟩

/-- A finite étale divisor remains finite étale on the actual comap model.
Over the strictly Henselian base it splits into disjoint sections with the
exact support of the pulled-back divisor. The finite family can be empty. -/
theorem exists_finiteEtaleBoundarySections_of_strictBaseChange
    {R S : Type u} [CommRing R] [CommRing S] [HenselianLocalRing S]
    [IsSepClosed (IsLocalRing.ResidueField S)] (i : R →+* S)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (I : X.IdealSheafData)
    [IsFiniteEtale (I.subschemeι ≫ f)] :
    let b := Spec.map (CommRingCat.ofHom i)
    let a := pullback.fst f b
    let f' := pullback.snd f b
    let J := I.comap a
    IsFiniteEtale (J.subschemeι ≫ f') ∧
      ∃ (T : Type u) (_ : Finite T) (m : T → (Spec (.of S) ⟶ pullback f b)),
        (∀ t, m t ≫ f' = 𝟙 _) ∧
        (J.support : Set (pullback f b : Scheme)) = ⋃ t, Set.range (m t) ∧
        (∀ t v, t ≠ v → Disjoint (Set.range (m t)) (Set.range (m v))) ∧
        (Nonempty T ↔ Nonempty J.subscheme) := by
  intro b a f' J
  let hFin : IsFiniteEtale (J.subschemeι ≫ f') :=
    MorphismProperty.of_isPullback (P := @IsFiniteEtale)
      (isPullback_comapBoundary_baseChange f b I) inferInstance
  exact ⟨hFin, exists_finiteEtaleBoundarySections_of_strictHenselian f' J⟩

end AnabelianGeometry.WeightFiltration
