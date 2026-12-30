/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.Extension

/-! # Extending a morphism from an open subscheme into a proper target -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Stacks Tag 0BX7 enlarges the given domain while retaining all its values.
Each enlargement represents the same rational map, hence its maximal domain
contains every missing valuation point. -/
theorem Scheme.PartialMap.mem_domain_of_proper_at_valuation
    {X Y S : Scheme.{u}} [IsIntegral X] (c : X ⟶ S) (p : Y ⟶ S) [IsProper p]
    (a : X.PartialMap Y) (ha : a.hom ≫ p = a.domain.ι ≫ c)
    (x : X) [ValuationRing (X.presheaf.stalk x)] : x ∈ a.toRationalMap.domain := by
  have fin : (irreducibleComponents X).Finite := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  obtain ⟨V, le, mem, g, _, eq⟩ := exists_open_extension_of_valuationRing_stalk
    c p x a.domain a.hom ha (a.dense_domain x) (.inl ⟨inferInstance, fin⟩)
  let b : X.PartialMap Y := ⟨V, a.dense_domain.mono le, g⟩
  refine Scheme.RationalMap.mem_domain.mpr ⟨b, mem, Scheme.PartialMap.toRationalMap_eq_iff.mpr ?_⟩
  refine ⟨a.domain, a.dense_domain, le, le_rfl, ?_⟩
  exact eq.trans a.restrict_id_hom.symm

theorem Scheme.PartialMap.domain_eq_top_of_valuation_complement
    {X Y S : Scheme.{u}} [IsIntegral X] (c : X ⟶ S) (p : Y ⟶ S) [IsProper p]
    (a : X.PartialMap Y) (ha : a.hom ≫ p = a.domain.ι ≫ c)
    (hv : ∀ x : X, x ∉ a.domain → ValuationRing (X.presheaf.stalk x)) :
    a.toRationalMap.domain = ⊤ := by
  refine top_unique fun x _ => ?_
  by_cases hx : x ∈ a.domain
  · exact a.le_domain_toRationalMap hx
  have : ValuationRing (X.presheaf.stalk x) := hv x hx
  exact a.mem_domain_of_proper_at_valuation c p ha x

/-- To extend a map into a proper target, it suffices to solve the extension
problem on dense opens containing every point with valuation stalk. -/
theorem extend_from_valuation_locus
    {X Y S W : Scheme.{u}} [IsIntegral X] [S.IsSeparated] (c : X ⟶ S) (p : Y ⟶ S) [IsProper p]
    (u : W ⟶ X) [IsOpenImmersion u] [Nonempty W] (f : W ⟶ Y) (hf : f ≫ p = u ≫ c)
    (extend : ∀ V : X.Opens, Dense (V : Set X) →
      (∀ x : X, ValuationRing (X.presheaf.stalk x) → x ∈ V) →
      ∀ v : V.toScheme ⟶ Y, v ≫ p = V.ι ≫ c →
        ∃ g : X ⟶ Y, g ≫ p = c ∧ V.ι ≫ g = v) :
    ∃ g : X ⟶ Y, g ≫ p = c ∧ u ≫ g = f := by
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  let a : X.PartialMap Y :=
    ⟨u.opensRange, u.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _),
      u.isoOpensRange.inv ≫ f⟩
  have ha : a.hom ≫ p = a.domain.ι ≫ c := by
    change (u.isoOpensRange.inv ≫ f) ≫ p = u.opensRange.ι ≫ c
    rw [Category.assoc, hf, Scheme.Hom.isoOpensRange_inv_comp_assoc]
  let b := a.toRationalMap.toPartialMap
  have sub : a.domain ≤ b.domain := a.le_domain_toRationalMap
  have agree : X.homOfLE sub ≫ b.hom = a.hom := a.toPartialMap_toRationalMap_restrict
  have over : b.hom ≫ p = b.domain.ι ≫ c := by
    have : IsDominant (X.homOfLE sub) := Opens.isDominant_homOfLE a.dense_domain sub
    apply ext_of_isDominant (X.homOfLE sub)
    rw [← Category.assoc, agree, ha, ← Category.assoc, Scheme.homOfLE_ι]
  have covers (x : X) (hx : ValuationRing (X.presheaf.stalk x)) : x ∈ b.domain :=
    a.mem_domain_of_proper_at_valuation c p ha x
  obtain ⟨g, base, eq⟩ := extend b.domain b.dense_domain covers b.hom over
  have res : a.domain.ι ≫ g = a.hom := by
    rw [← X.homOfLE_ι sub, Category.assoc, eq, agree]
  change u.opensRange.ι ≫ g = u.isoOpensRange.inv ≫ f at res
  refine ⟨g, base, ?_⟩
  rw [← u.isoOpensRange_hom_ι, Category.assoc, res, Iso.hom_inv_id_assoc]

/-- The maximal representative has invertible domain inclusion when defined everywhere. -/
theorem Scheme.PartialMap.exists_extension_of_valuation_complement
    {X Y S : Scheme.{u}} [IsIntegral X] [S.IsSeparated] (c : X ⟶ S) (p : Y ⟶ S) [IsProper p]
    (a : X.PartialMap Y) (ha : a.hom ≫ p = a.domain.ι ≫ c)
    (hv : ∀ x : X, x ∉ a.domain → ValuationRing (X.presheaf.stalk x)) :
    ∃ g : X ⟶ Y, g ≫ p = c ∧ a.domain.ι ≫ g = a.hom := by
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  let b := a.toRationalMap.toPartialMap
  have full : b.domain = ⊤ := a.domain_eq_top_of_valuation_complement c p ha hv
  have : IsIso b.domain.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (b.domain.opensRange_ι.trans full)
  let g := inv b.domain.ι ≫ b.hom
  have restrict : a.domain.ι ≫ g = a.hom := by
    rw [← X.homOfLE_ι a.le_domain_toRationalMap, Category.assoc]
    change X.homOfLE a.le_domain_toRationalMap ≫ b.domain.ι ≫ inv b.domain.ι ≫ b.hom = _
    erw [IsIso.hom_inv_id_assoc]
    exact a.toPartialMap_toRationalMap_restrict
  have : IsDominant a.domain.ι :=
    ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact a.dense_domain⟩
  exact ⟨g, ext_of_isDominant a.domain.ι (by rw [← Category.assoc, restrict, ha]), restrict⟩

theorem exists_extension_of_open_valuation_complement
    {X Y S W : Scheme.{u}} [IsIntegral X] [S.IsSeparated] (c : X ⟶ S) (p : Y ⟶ S) [IsProper p]
    (u : W ⟶ X) [IsOpenImmersion u] [Nonempty W] (f : W ⟶ Y) (hf : f ≫ p = u ≫ c)
    (hv : ∀ x : X, x ∉ Set.range u.base → ValuationRing (X.presheaf.stalk x)) :
    ∃ g : X ⟶ Y, g ≫ p = c ∧ u ≫ g = f := by
  let a : X.PartialMap Y :=
    ⟨u.opensRange, u.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _),
      u.isoOpensRange.inv ≫ f⟩
  have ha : a.hom ≫ p = a.domain.ι ≫ c := by
    change (u.isoOpensRange.inv ≫ f) ≫ p = u.opensRange.ι ≫ c
    rw [Category.assoc, hf, Scheme.Hom.isoOpensRange_inv_comp_assoc]
  obtain ⟨g, over, eq⟩ := a.exists_extension_of_valuation_complement c p ha hv
  refine ⟨g, over, ?_⟩
  change u.opensRange.ι ≫ g = u.isoOpensRange.inv ≫ f at eq
  rw [← u.isoOpensRange_hom_ι, Category.assoc, eq, Iso.hom_inv_id_assoc]

theorem exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
    {κ : Type u} [Field κ] {C U P : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of κ)) [IsIntegral C]
    (u : U ⟶ C) [IsOpenImmersion u] [Nonempty U]
    (hreg : ∀ x : C, x ∉ Set.range u.base → IsDiscreteValuationRing (C.presheaf.stalk x))
    (p : P ⟶ Spec (CommRingCat.of κ)) [IsProper p]
    (f : U ⟶ P) (hf : f ≫ p = u ≫ c) :
    ∃ g : C ⟶ P, g ≫ p = c ∧ u ≫ g = f := by
  refine exists_extension_of_open_valuation_complement c p u f hf fun x hx => ?_
  have : IsDiscreteValuationRing (C.presheaf.stalk x) := hreg x hx
  infer_instance

end AlgebraicGeometry
