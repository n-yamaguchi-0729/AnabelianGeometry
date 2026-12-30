/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Tactic.Set
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover

import Nyll.SchemeTheory.Gluing.TwoOpenOverlap

/-! # Maximal domains for differences -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GoodReductionJacobian

private theorem dominant_between_opens {X : Scheme.{u}} {V W : X.Opens}
    (i : V ≤ W) (h : (W : Set X) ⊆ closure (V : Set X)) :
    IsDominant (X.homOfLE i) := by
  rw [isDominant_iff]
  intro x
  rw [W.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← Set.range_comp]
  change (W.ι x) ∈ closure (Set.range (X.homOfLE i ≫ W.ι))
  rw [Scheme.homOfLE_ι, Scheme.Opens.range_ι]
  exact h x.property

/-- The canonical representative absorbs any map agreeing on a dense part of its own open. -/
private theorem maximal_domain {X Y : Scheme.{u}} [IsReduced X] [Y.IsSeparated]
    (r : X.RationalMap Y) (V : X.Opens) (g : V.toScheme ⟶ Y)
    (D : X.Opens) (i : D ≤ r.domain ⊓ V) (hd : (V : Set X) ⊆ closure (D : Set X))
    (e : X.homOfLE (i.trans inf_le_left) ≫ r.toPartialMap.hom =
      X.homOfLE (i.trans inf_le_right) ≫ g) :
    V ≤ r.domain ∧ ∀ (S : Scheme.{u}) (a : S ⟶ V.toScheme) (b : S ⟶ r.domain.toScheme),
      a ≫ V.ι = b ≫ r.domain.ι → a ≫ g = b ≫ r.toPartialMap.hom := by
  have : IsDominant (X.homOfLE i) := dominant_between_opens i fun _ hx ↦ hd hx.2
  have : IsReduced (r.domain ⊓ V).toScheme := isReduced_of_isOpenImmersion (r.domain ⊓ V).ι
  have eq : X.homOfLE (inf_le_left : r.domain ⊓ V ≤ r.domain) ≫ r.toPartialMap.hom =
      X.homOfLE (inf_le_right : r.domain ⊓ V ≤ V) ≫ g := by
    apply ext_of_isDominant (X.homOfLE i)
    refine (Category.assoc _ _ r.toPartialMap.hom).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ g)
    rw [Scheme.homOfLE_homOfLE]
    exact (congrArg (· ≫ r.toPartialMap.hom) (X.homOfLE_homOfLE i inf_le_left)).trans e
  have l : r.domain ≤ r.domain ⊔ V := le_sup_left
  have m : V ≤ r.domain ⊔ V := le_sup_right
  have cover : Set.range (X.homOfLE l).base ∪ Set.range (X.homOfLE m).base = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases x.property with hx | hx
    · exact Or.inl ⟨⟨x.val, hx⟩, X.homOfLE_apply' l x.val hx⟩
    · exact Or.inr ⟨⟨x.val, hx⟩, X.homOfLE_apply' m x.val hx⟩
  have square := isPushout_of_covering_open_pair _ _ cover _ _ (isPullback_opens_inf_le l m)
  let q : X.PartialMap Y :=
    ⟨r.domain ⊔ V, r.dense_domain.mono l, square.desc r.toPartialMap.hom g eq⟩
  have left : X.homOfLE l ≫ q.hom = r.toPartialMap.hom := square.inl_desc _ _ _
  have right : X.homOfLE m ≫ q.hom = g := square.inr_desc _ _ _
  have represents : q.toRationalMap = r := by
    rw [← q.restrict_toRationalMap _ r.dense_domain l]
    have he : q.restrict _ r.dense_domain l = r.toPartialMap := by
      refine Scheme.PartialMap.ext (q.restrict _ r.dense_domain l) r.toPartialMap rfl ?_
      change X.homOfLE l ≫ q.hom = (X.isoOfEq (rfl : r.domain = r.domain)).hom ≫
        r.toPartialMap.hom
      rw [Scheme.isoOfEq_rfl, Iso.refl_hom]
      exact left.trans (Category.id_comp r.toPartialMap.hom).symm
    rw [he, Scheme.RationalMap.toRationalMap_toPartialMap]
  have inclusion := q.le_domain_toRationalMap
  rw [represents] at inclusion
  refine ⟨m.trans inclusion, fun S a b he ↦ ?_⟩
  have eq' : a ≫ X.homOfLE m = b ≫ X.homOfLE l := by
    apply (cancel_mono (r.domain ⊔ V).ι).mp
    simpa only [Category.assoc, Scheme.homOfLE_ι] using he
  exact (congrArg (a ≫ ·) right.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.hom) eq').trans
      ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) left))))

theorem RelativeGroupLaw.exists_isGreatest_opens_difference_extension_over_base
    (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈
        W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.val =
          (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.val →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
          a' ≫ d'.val = a ≫ d.val) := by
  have : IsReduced (pullback t t) :=
    isReduced_of_smooth_of_isReduced (pullback.fst t t ≫ t)
  have : A.IsSeparated := by
    constructor
    rw [← terminal.comp_from f]
    infer_instance
  let U := (pullback.fst t t) ⁻¹ᵁ V ⊓ (pullback.snd t t) ⁻¹ᵁ V
  let s := U.ι ≫ pullback.fst t t ≫ t
  let l := (pullback.fst t t).resLE V U inf_le_left
  let m := (pullback.snd t t).resLE V U inf_le_right
  have hl : l ≫ V.ι = U.ι ≫ pullback.fst t t := Scheme.Hom.resLE_comp_ι _ _
  have hm : m ≫ V.ι = U.ι ≫ pullback.snd t t := Scheme.Hom.resLE_comp_ι _ _
  let x : SchemeHomOver s f := ⟨l ≫ v.val, by
    rw [Category.assoc, v.property, ← Category.assoc, hl, Category.assoc]⟩
  let y : SchemeHomOver s f := ⟨m ≫ v.val, by
    rw [Category.assoc, v.property, ← Category.assoc, hm, Category.assoc, ← pullback.condition]⟩
  have dense : Dense (U : Set ↑(pullback t t)) :=
    (hV.preimage (pullback.fst t t).isOpenMap).inter_of_isOpen_left
      (hV.preimage (pullback.snd t t).isOpenMap) ((pullback.fst t t) ⁻¹ᵁ V).is_open'
  let _ := G.pointGroup s
  let p : (pullback t t).PartialMap A := ⟨U, dense, (x / y).val⟩
  have : p.IsOver (pullback.fst t t ≫ t) f := by
    rw [Scheme.PartialMap.isOver_iff, Scheme.PartialMap.compHom_hom]
    exact (x / y).property
  let r := p.toRationalMap
  have hr : r.IsOver (pullback.fst t t ≫ t) f := inferInstanceAs
    (p.toRationalMap.IsOver (pullback.fst t t ≫ t) f)
  have hOver : r.toPartialMap.IsOver (pullback.fst t t ≫ t) f := inferInstance
  let d : SchemeHomOver (r.domain.ι ≫ pullback.fst t t ≫ t) f :=
    ⟨r.toPartialMap.hom, Scheme.PartialMap.isOver_iff.mp hOver⟩
  have i : U ≤ r.domain := p.le_domain_toRationalMap
  refine ⟨r.domain, d, fun _ h₁ h₂ ↦ i ⟨h₁, h₂⟩, ?_,
    fun W g D j hd e ↦ maximal_domain r W g.val D j hd e⟩
  intro S a b c hb hc
  have range : Set.range (a ≫ r.domain.ι).base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (a ≫ r.domain.ι ≫ pullback.fst t t).base z ∈ V ∧
      (a ≫ r.domain.ι ≫ pullback.snd t t).base z ∈ V
    rw [hb, hc]
    exact ⟨(b.base z).property, (c.base z).property⟩
  let j := IsOpenImmersion.lift U.ι (a ≫ r.domain.ι) range
  have hj : j ≫ U.ι = a ≫ r.domain.ι := IsOpenImmersion.lift_fac _ _ _
  have ja : j ≫ (pullback t t).homOfLE i = a := by
    rw [← cancel_mono r.domain.ι, Category.assoc, Scheme.homOfLE_ι, hj]
  have jb : j ≫ l = b := by
    rw [← cancel_mono V.ι, Category.assoc, hl, ← Category.assoc, hj, Category.assoc, hb]
  have jc : j ≫ m = c := by
    rw [← cancel_mono V.ι, Category.assoc, hm, ← Category.assoc, hj, Category.assoc, hc]
  let u := a ≫ r.domain.ι ≫ pullback.fst t t ≫ t
  let _ := G.pointGroup u
  let φ := G.restrictionHom s u j (by unfold s u; rw [← Category.assoc, hj, Category.assoc])
  have recovery : φ (x / y) * φ y = φ x := by rw [map_div, div_mul_cancel]
  refine Eq.trans ?_ (recovery.trans ?_)
  · apply congrArg₂ (G.mul u)
    · apply Subtype.ext
      have he : (pullback t t).homOfLE i ≫ d.val = (x / y).val :=
        p.toPartialMap_toRationalMap_restrict
      change a ≫ d.val = j ≫ (x / y).val
      rw [← he]
      exact (congrArg (· ≫ d.val) ja).symm.trans (Category.assoc _ _ _)
    · apply Subtype.ext
      change c ≫ v.val = j ≫ m ≫ v.val
      rw [← Category.assoc, jc]
  · apply Subtype.ext
    change j ≫ l ≫ v.val = b ≫ v.val
    rw [← Category.assoc, jb]

theorem RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T))
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p ∈
        W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
              Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val, by rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
            Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.val =
          (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.val →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
          a' ≫ d'.val = a ≫ d.val) :=
  G.exists_isGreatest_opens_difference_extension_over_base k t V hV v

end GoodReductionJacobian
