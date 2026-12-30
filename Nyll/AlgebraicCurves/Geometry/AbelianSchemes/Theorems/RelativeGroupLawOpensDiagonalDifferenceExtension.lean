/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Order.KrullDimension
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.RingTheory.RegularLocal.CohenMacaulay
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawIsGreatestOpensDifferenceExtension
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Nyll.SchemeTheory.RingTheory.RegularLocal.QuotientRegular
public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.RationalMapSpecializesKrullDimensionLeOne
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra

import Nyll.SchemeTheory.Affine.StalkLocalization
import Nyll.SchemeTheory.Divisors.ConnectedComplement
import Nyll.SchemeTheory.LocalGeometry.SmoothRegularStalks
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

/-! # Extending differences around the diagonal -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Topology

universe u

namespace GoodReductionJacobian.RelativeGroupLaw

/-- A prime of codimension at most one is principal in a regular local ring.
After any local base change a minimal prime over its image still has height at most one. -/
private theorem transfer_prime {R B : Type u} [CommRing R] [CommRing B]
    [IsRegularLocalRing R] [IsLocalRing B] [IsNoetherianRing B]
    (φ : R →+* B) [IsLocalHom φ] (p : PrimeSpectrum R) (hp : p.asIdeal.height ≤ 1) :
    ∃ q : PrimeSpectrum B, q.asIdeal.height ≤ 1 ∧ p.asIdeal ≤ q.asIdeal.comap φ := by
  have : IsDomain R := IsRegularLocalRing.isDomain R
  have : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  have : p.asIdeal.IsPrime := p.isPrime
  have : Submodule.IsPrincipal p.asIdeal := by
    by_cases h : p.asIdeal = ⊥
    · rw [h]
      infer_instance
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hp
      (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr h)))
  have : Submodule.IsPrincipal (p.asIdeal.map φ) := by
    rw [← Ideal.span_singleton_generator p.asIdeal, Ideal.map_span, Set.image_singleton]
    infer_instance
  have incl : p.asIdeal.map φ ≤ IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap]
    exact IsLocalRing.le_maximalIdeal p.isPrime.ne_top
  obtain ⟨q, hq⟩ := (p.asIdeal.map φ).nonempty_minimalPrimes
    (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top incl)
  exact ⟨⟨q, hq.isPrime⟩, Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq,
    Ideal.map_le_iff_le_comap.mp hq.le⟩

/-- A codimension-one obstruction in the target specializes to the image of
a codimension-at-most-one point above a generalization of the given source point. -/
private theorem transfer_point {T X : Scheme.{u}} [IsLocallyNoetherian T]
    (g : T ⟶ X) (x : T) [IsRegularLocalRing (X.presheaf.stalk (g x))]
    (z : X) (hz : z ⤳ g x) (dim : ringKrullDim (X.presheaf.stalk z) ≤ 1) :
    ∃ w : T, w ⤳ x ∧ ringKrullDim (T.presheaf.stalk w) ≤ 1 ∧ z ⤳ g w := by
  have mem : z ∈ Set.range (X.fromSpecStalk (g x)) := by
    rw [Scheme.range_fromSpecStalk]
    exact hz
  obtain ⟨p, rfl⟩ := mem
  erw [X.ringKrullDim_stalk_fromSpecStalk_eq_height] at dim
  obtain ⟨q, hq, le⟩ := transfer_prime (g.stalkMap x).hom p (by exact_mod_cast dim)
  refine ⟨T.fromSpecStalk x q, ?_, ?_, ?_⟩
  · have mem : T.fromSpecStalk x q ∈ Set.range (T.fromSpecStalk x) := ⟨q, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at mem
  · rw [T.ringKrullDim_stalk_fromSpecStalk_eq_height]
    exact_mod_cast hq
  · have sp : p ⤳ (Spec.map (g.stalkMap x)) q :=
      (PrimeSpectrum.le_iff_specializes _ _).mp le
    erw [← Scheme.Hom.comp_apply, ← Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply]
    exact sp.map (X.fromSpecStalk (g x)).continuous

/-- Extend an affine-valued restriction over an integral chart, then test
the resulting morphism against maximality on the ambient scheme. -/
private theorem affine_test {X A S : Scheme.{u}} [IsReduced X] [S.IsSeparated]
    (s : X ⟶ S) (f : A ⟶ S) (W : X.Opens) (d : SchemeHomOver (W.ι ≫ s) f)
    (maximal : ∀ (B : X.Opens) (e : SchemeHomOver (B.ι ≫ s) f)
      (D : X.Opens) (i : D ≤ W ⊓ B), (B : Set X) ⊆ closure (D : Set X) →
        X.homOfLE (i.trans inf_le_left) ≫ d.val = X.homOfLE (i.trans inf_le_right) ≫ e.val → B ≤ W)
    (P : X.Opens) [IsIntegral P.toScheme] [IsLocallyNoetherian P.toScheme]
    (normal : ∀ x : P.toScheme, IsIntegrallyClosed (P.toScheme.presheaf.stalk x))
    (H : A.Opens) [IsAffine H.toScheme] (U : P.toScheme.Opens)
    (ℓ : U.toScheme ⟶ W.toScheme) (k : U.toScheme ⟶ H.toScheme)
    (hl : ℓ ≫ W.ι = U.ι ≫ P.ι) (hk : k ≫ H.ι = ℓ ≫ d.val)
    (y : P.toScheme) (hn : (U : Set P.toScheme).Nonempty)
    (hu : ∀ z : P.toScheme, z ⤳ y → ringKrullDim (P.toScheme.presheaf.stalk z) ≤ 1 → z ∈ U) :
    P.ι y ∈ W := by
  let p : P.toScheme.PartialMap H.toScheme := ⟨U, U.isOpen.dense hn, k⟩
  let r := p.toRationalMap
  have i : U ≤ r.domain := p.le_domain_toRationalMap
  have hy : y ∈ r.domain := by
    by_contra h
    obtain ⟨z, hz, sp, dim⟩ :=
      Scheme.RationalMap.exists_specializes_ringKrullDim_le_one_of_not_mem_domain normal r y h
    exact hz (i (hu z sp dim))
  let B := P.ι ''ᵁ r.domain
  let D := P.ι ''ᵁ U
  let α := P.ι.isoImage r.domain
  let β := P.ι.isoImage U
  have j : D ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem : (U.ι ≫ P.ι) ⟨x, hx⟩ ∈ W := by
      rw [← hl]
      exact (ℓ ⟨x, hx⟩).property
    exact hmem
  have m : D ≤ B := P.ι.image_mono i
  have dense : (B : Set X) ⊆ closure (D : Set X) := by
    rintro _ ⟨x, _, rfl⟩
    exact image_closure_subset_closure_image P.ι.continuous ⟨x, p.dense_domain x, rfl⟩
  let b := α.inv ≫ r.toPartialMap.hom ≫ H.ι
  have restrict : X.homOfLE j ≫ d.val = X.homOfLE m ≫ b := by
    have left : β.hom ≫ X.homOfLE j = ℓ := by
      rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, hl]
      exact Scheme.Hom.isoImage_hom_ι _ _
    have right : β.hom ≫ X.homOfLE m = P.toScheme.homOfLE i ≫ α.hom :=
      P.ι.isoImage_hom_homOfLE _ _ i
    have res : P.toScheme.homOfLE i ≫ r.toPartialMap.hom = k :=
      p.toPartialMap_toRationalMap_restrict
    unfold b
    erw [← cancel_epi β.hom, ← Category.assoc, left, ← Category.assoc, right,
      Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, res, hk]
  have hbase : b ≫ f = B.ι ≫ s := by
    have : IsDominant (X.homOfLE m) := by
      rw [isDominant_iff]
      intro x
      rw [B.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
        ← Set.range_comp]
      change B.ι x ∈ closure (Set.range (X.homOfLE m ≫ B.ι))
      rw [Scheme.homOfLE_ι, Scheme.Opens.range_ι]
      exact dense x.property
    apply ext_of_isDominant (X.homOfLE m)
    rw [← Category.assoc, ← restrict, Category.assoc, d.property, ← Category.assoc,
      Scheme.homOfLE_ι, ← Category.assoc, Scheme.homOfLE_ι]
  exact maximal B ⟨b, hbase⟩ D (le_inf j m) dense restrict ⟨y, hy, rfl⟩

theorem exists_opens_diagonal_difference_extension_regular
    (k : Type u) [CommRing k] [IsDomain k] [IsLocalRing k] [IsRegularRing k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val,
              by rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
                Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val,
            by rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
              Category.assoc]⟩) := by
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have : IsLocallyNoetherian (pullback t t) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst t t ≫ t)
  have : IsReduced (pullback t t) :=
    isReduced_of_smooth_of_isReduced (pullback.fst t t ≫ t)
  have gen (x : T) : ∃ z : T, z ∈ V ∧ z ⤳ x := by
    have : IsRegularLocalRing (T.presheaf.stalk x) := Smooth.isRegularLocalRing_stalk_over_spec t x
    have : IsDomain (T.presheaf.stalk x) := IsRegularLocalRing.isDomain _
    let p : PrimeSpectrum (T.presheaf.stalk x) := ⊥
    refine ⟨T.fromSpecStalk x p, hV _ ?_, ?_⟩
    · rw [T.ringKrullDim_stalk_fromSpecStalk_eq_height]
      have h : p.asIdeal.height = 0 := Ideal.height_bot
      rw [h]
      exact_mod_cast zero_le_one
    · have mem : T.fromSpecStalk x p ∈ Set.range (T.fromSpecStalk x) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at mem
  have dense : Dense (V : Set T) := by
    intro x
    obtain ⟨z, hz, sp⟩ := gen x
    exact closure_mono (Set.singleton_subset_iff.mpr hz) (specializes_iff_mem_closure.mp sp)
  obtain ⟨W, d, both, recover, maximal⟩ :=
    G.exists_isGreatest_opens_difference_extension_over_base k t V dense v
  refine ⟨W, d, ?_, recover⟩
  let Δ := pullback.diagonal t
  have inside : V ≤ Δ ⁻¹ᵁ W := by
    intro z hz
    apply both (Δ z)
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]
      exact hz
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]
      exact hz
  let a := Δ.resLE W V inside
  have ha : a ≫ W.ι = V.ι ≫ Δ := Scheme.Hom.resLE_comp_ι _ _
  let u := a ≫ W.ι ≫ pullback.fst t t ≫ t
  let e := (G.one (𝟙 (Spec (.of k)))).val
  have unit : a ≫ d.val = u ≫ e := by
    have eq := recover _ a (𝟙 V.toScheme) (𝟙 V.toScheme)
      (by rw [← Category.assoc, ha, Category.assoc, pullback.diagonal_fst, Category.comp_id,
        Category.id_comp])
      (by rw [← Category.assoc, ha, Category.assoc, pullback.diagonal_snd, Category.comp_id,
        Category.id_comp])
    have cancel (x y : SchemeHomOver u f) (h : G.mul u x y = y) : x = G.one u := by
      let _ := G.pointGroup u
      exact mul_right_cancel (h.trans (_root_.one_mul y).symm)
    exact congrArg Subtype.val ((cancel _ _ eq).trans
      (G.one_natural (𝟙 _) u u (Category.comp_id _)).symm)
  obtain ⟨H, hH, he, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := A) (x := e (IsLocalRing.closedPoint k)) (U := ⊤) trivial
  have : IsAffine H.toScheme := hH
  intro x
  have : IsRegularLocalRing ((pullback t t).presheaf.stalk (Δ x)) :=
    Smooth.isRegularLocalRing_stalk_over_spec (pullback.fst t t ≫ t) _
  have : IsDomain ((pullback t t).presheaf.stalk (Δ x)) := IsRegularLocalRing.isDomain _
  obtain ⟨C, ho, hx, irr⟩ := Scheme.exists_isIrreducible_open_of_isDomain_stalk (Δ x)
  let P : (pullback t t).Opens := ⟨C, ho⟩
  have : IrreducibleSpace P.toScheme := Subtype.irreducibleSpace irr
  have : IsIntegral P.toScheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, inferInstance⟩
  have normal (z : P.toScheme) : IsIntegrallyClosed (P.toScheme.presheaf.stalk z) := by
    have : IsRegularLocalRing ((pullback t t).presheaf.stalk z.val) :=
      Smooth.isRegularLocalRing_stalk_over_spec (pullback.fst t t ≫ t) _
    have : IsIntegrallyClosed ((pullback t t).presheaf.stalk z.val) :=
      isIntegrallyClosed_of_isRegularLocalRing _
    exact IsIntegrallyClosed.of_equiv (P.stalkIso z).symm.commRingCatIsoToRingEquiv
  let U := P.ι ⁻¹ᵁ (W.ι ''ᵁ (d.val ⁻¹ᵁ H))
  have incl : U ≤ P.ι ⁻¹ᵁ W := by
    intro z hz
    obtain ⟨w, _, hw⟩ := hz
    change P.ι z ∈ W
    rw [← hw]
    exact w.property
  let ℓ := P.ι.resLE W U incl
  have hl : ℓ ≫ W.ι = U.ι ≫ P.ι := Scheme.Hom.resLE_comp_ι _ _
  have range : Set.range (ℓ ≫ d.val).base ⊆ Set.range H.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, eq⟩ := z.property
    have same : ℓ z = w := by
      apply W.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hl]
      exact eq.symm
    rw [Scheme.Hom.comp_apply, same]
    exact hw
  have on_diag (z : T) (hz : z ∈ V) (sp : z ⤳ x) :
      ∃ w : P.toScheme, P.ι w = Δ z ∧ w ∈ U := by
    let q : V.toScheme := ⟨z, hz⟩
    refine ⟨⟨Δ z, (sp.map Δ.continuous).mem_open ho hx⟩, rfl, a q, ?_, ?_⟩
    · change d.val (a q) ∈ H
      rw [← Scheme.Hom.comp_apply, unit]
      exact ((IsLocalRing.specializes_closedPoint (u q)).map e.continuous).mem_open H.isOpen he
    · exact congrArg (fun g : V.toScheme ⟶ pullback t t ↦ g q) ha
  obtain ⟨z, hz, sp⟩ := gen x
  obtain ⟨w, _, hw⟩ := on_diag z hz sp
  refine affine_test (pullback.fst t t ≫ t) f W d
    (fun B b D i hd eq ↦ (maximal B b D i hd eq).1) P normal H U ℓ
    (IsOpenImmersion.lift H.ι (ℓ ≫ d.val) range) hl (IsOpenImmersion.lift_fac _ _ _)
    ⟨Δ x, hx⟩ ⟨w, hw⟩ ?_
  intro y hy hd
  have dim : ringKrullDim ((pullback t t).presheaf.stalk (P.ι y)) ≤ 1 :=
    (P.stalkIso y).symm.commRingCatIsoToRingEquiv.ringKrullDim.trans_le hd
  obtain ⟨r, hr, dimr, yr⟩ := transfer_point Δ x (P.ι y) (hy.map P.ι.continuous) dim
  obtain ⟨q, hq, hU⟩ := on_diag r (hV r dimr) hr
  rw [← hq] at yr
  exact (P.ι.isOpenEmbedding.isInducing.specializes_iff.mp yr).mem_open U.isOpen hU

theorem exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.val, by rw [Category.assoc, d.property]⟩
            ⟨c ≫ v.val,
              by rw [Category.assoc, v.property, ← Category.assoc, ← hc, Category.assoc,
                Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.val,
            by rw [Category.assoc, v.property, ← Category.assoc, ← hb, Category.assoc,
              Category.assoc]⟩) :=
  G.exists_opens_diagonal_difference_extension_regular k t V hV v

end GoodReductionJacobian.RelativeGroupLaw
