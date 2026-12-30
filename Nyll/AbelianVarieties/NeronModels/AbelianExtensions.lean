/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Nyll.AbelianVarieties.Geometry.Extensions
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Nyll.AbelianVarieties.NeronModels.OpenExtensions
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic

/-! # Extensions of abelian varieties -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

private theorem extendWithLaw
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} [Smooth f] [IsSeparated f]
    (law : RelativeGroupLaw R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
      x.val ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.val = v.val :=
  by
    obtain ⟨W, d, hd⟩ :=
      RelativeGroupLaw.exists_opens_diagonal_difference_extension R law t V hVη hVs v
    exact RelativeGroupLaw.exists_extension_of_diagonal_difference_extension
      R law t V hVη hVs v W d hd

theorem exists_extension_of_subset_opens
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
      x.val ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.val = v.val :=
  by
    have : Smooth f := hA.smooth
    have : IsProper f := hA.proper
    exact hA.hasGroupLaw.elim fun law => extendWithLaw R law t V hVη hVs v

namespace NGlue

/-- If the base change lands in the open, testing maps on that open is sufficient. -/
theorem cancel_chart {B C T Z : Scheme.{u}} (c : C ⟶ B) (t : T ⟶ B) (V : T.Opens)
    (inside : Set.range (pullback.fst t c).base ⊆ Set.range V.ι.base)
    {a b : pullback t c ⟶ Z}
    (eq : (fibreRestrictAlong c t (V.ι ≫ t) ⟨V.ι, rfl⟩).val ≫ a =
      (fibreRestrictAlong c t (V.ι ≫ t) ⟨V.ι, rfl⟩).val ≫ b) : a = b := by
  have square := fibreRestrictAlong_cartesian c t (V.ι ≫ t) ⟨V.ι, rfl⟩
  let l := IsOpenImmersion.lift V.ι (pullback.fst t c) inside
  have w : 𝟙 _ ≫ pullback.fst t c = l ≫ V.ι :=
    (Category.id_comp _).trans (IsOpenImmersion.lift_fac _ _ _).symm
  have pre := congrArg (fun k => square.lift (𝟙 _) l w ≫ k) eq
  rwa [← Category.assoc, ← Category.assoc, square.lift_fst, Category.id_comp,
    Category.id_comp] at pre

/-- Extend across a complement missing the generic fibre and all generic points
of the special fibre. This also applies to smooth groups without properness. -/
theorem liftFromOpen
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A T : Scheme.{u}} {f : A ⟶ Spec (.of R)} [Smooth f] [IsSeparated f]
    (law : RelativeGroupLaw R f) (t : T ⟶ Spec (.of R)) [Smooth t]
    (target : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (data : ∃ (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f),
      (∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
      (∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
          x.val ∈ V) ∧
      (genericFibreRestrict R K f (V.ι ≫ t) v).val =
        pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans
            (Category.id_comp _).symm) ≫ target.val) :
    ∃ φ : SchemeHomOver t f, genericFibreRestrict R K f t φ = target := by
    obtain ⟨V, v, contains, meets, agrees⟩ := data
    obtain ⟨φ, extendsOn⟩ := extendWithLaw R law t V contains meets v
    let j : SchemeHomOver (V.ι ≫ t) t := ⟨V.ι, rfl⟩
    have localEq : NeronModelInfra.schemeHomOverComp j φ = v := Subtype.ext extendsOn
    refine ⟨φ, Subtype.ext (NGlue.cancel_chart (specGenericFibreInclusion R K) t V ?_ ?_)⟩
    · rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      apply contains
      change (pullback.fst t (specGenericFibreInclusion R K) ≫ t).base x ≠ _
      rw [pullback.condition]
      open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication in
        exact specGenericFibreInclusion_ne_closedPoint R K _
    · have natural := genericFibreRestrict_schemeHomOverComp R K f t (V.ι ≫ t) j φ
      rw [localEq] at natural
      have compare := (congrArg Subtype.val natural.symm).trans agrees
      have changeChart := genericFibreRestrict_coe_eq_pullbackMap (K := K) t (V.ι ≫ t) j
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      change (genericFibreRestrict R K t (V.ι ≫ t) j).val ≫ _ =
        (genericFibreRestrict R K t (V.ι ≫ t) j).val ≫ _
      exact compare.trans (congrArg (fun k => k ≫ target.val) changeChart.symm)

end NGlue

theorem genericFibreRestrict_surjective_of_quasiCompact
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (hA : AbelianSchemePropertyBundle R f)
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t] :
    Function.Surjective (genericFibreRestrict R K f t) :=
  by
    intro target
    have : IsProper f := hA.proper
    have : Smooth f := hA.smooth
    exact hA.hasGroupLaw.elim fun law => NGlue.liftFromOpen R K law t target
      (exists_opens_extension_of_isProper_of_smooth R K f t target)

end GoodReductionJacobian.AbelianSchemePropertyBundle
