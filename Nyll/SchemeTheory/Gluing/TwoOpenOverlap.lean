/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import StacksFrontier.AlgebraicGeometry.Limits.OpenImmersionPushout

/-! # Comparing charts under a two-open gluing

Stacks supplies the covering and overlap of the pushout. A Cartesian
comparison on the overlap identifies the preimage of each chart.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

theorem pushout_jointly_surjective
    {W A B : Scheme.{u}} (f : W ⟶ A) (g : W ⟶ B)
    [IsOpenImmersion f] [IsOpenImmersion g] (x : ↑(pushout f g)) :
    (∃ a, pushout.inl f g a = x) ∨ (∃ b, pushout.inr f g b = x) := by
  change x ∈ (pushout.inl f g).opensRange ⊔ (pushout.inr f g).opensRange
  rw [opensRange_pushout_inl_sup_opensRange_pushout_inr]
  exact Set.mem_univ _

theorem range_of_two_open_gluing
    {S U V O A B W Z : Scheme.{u}}
    (u : U ⟶ S) (v : V ⟶ S) (iU : O ⟶ U) (iV : O ⟶ V)
    (hO : IsPullback iU iV u v)
    (a : A ⟶ U) (b : B ⟶ V) (f : W ⟶ A) (g : W ⟶ B) (l : W ⟶ O)
    (hB : IsPullback g l b iV)
    (ia : A ⟶ Z) (ib : B ⟶ Z) (q : Z ⟶ S)
    (hab : f ≫ ia = g ≫ ib)
    (ha : ia ≫ q = a ≫ u) (hb : ib ≫ q = b ≫ v)
    (hc : ∀ z : Z, (∃ x, ia x = z) ∨ (∃ y, ib y = z)) :
    q ⁻¹' Set.range u = Set.range ia := by
  ext z
  constructor
  · rintro ⟨s, hs⟩
    rcases hc z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, rfl⟩
    · have hsy : u s = v (b y) := by
        rw [← Scheme.Hom.comp_apply, ← hb, Scheme.Hom.comp_apply]
        exact hs
      obtain ⟨o, _, ho⟩ := Scheme.exists_preimage_of_isPullback hO s (b y) hsy
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback hB y o ho.symm
      refine ⟨f w, ?_⟩
      rw [← Scheme.Hom.comp_apply, hab, Scheme.Hom.comp_apply, hw]
  · rintro ⟨x, rfl⟩
    refine ⟨a x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha]

/-- An arbitrary pair of open immersions covering a scheme realizes
that scheme as the pushout along their given pullback. -/
theorem isPushout_of_covering_open_pair
    {X U V W : Scheme.{u}} (u : U ⟶ X) (v : V ⟶ X)
    [IsOpenImmersion u] [IsOpenImmersion v]
    (cover : Set.range u.base ∪ Set.range v.base = Set.univ)
    (a : W ⟶ U) (b : W ⟶ V) (sq : IsPullback a b u v) :
    IsPushout a b u v := by
  have full : u.opensRange ⊔ v.opensRange = ⊤ := TopologicalSpace.Opens.ext cover
  have : IsOpenImmersion a :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  let D := u.opensRange ⊓ v.opensRange
  have part : Set.range D.ι = Set.range (a ≫ u) := by
    rw [Scheme.Opens.range_ι]
    ext x
    constructor
    · rintro ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
      obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback sq l r (hl.trans hr.symm)
      exact ⟨w, by rw [Scheme.Hom.comp_apply, hw]; exact hl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨a w, rfl⟩, b w, congrArg (fun t : W ⟶ X => t w) sq.w.symm⟩
  let e := IsOpenImmersion.isoOfRangeEq D.ι (a ≫ u) part
  have he : e.hom ≫ a ≫ u = D.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine (isPushout_opens_ι_of_sup_eq_top full).of_iso e u.isoOpensRange.symm
    v.isoOpensRange.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_mono u).mp
    rw [Category.assoc, Category.assoc, he, Iso.symm_hom, u.isoOpensRange_inv_comp, X.homOfLE_ι]
  · apply (cancel_mono v).mp
    rw [Category.assoc, Category.assoc, ← sq.w, he, Iso.symm_hom, v.isoOpensRange_inv_comp,
      X.homOfLE_ι]
  · exact (Category.comp_id _).trans u.isoOpensRange_inv_comp.symm
  · exact (Category.comp_id _).trans v.isoOpensRange_inv_comp.symm

end AlgebraicGeometry
