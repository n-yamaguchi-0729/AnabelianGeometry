/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.AbelianSchemeFlatFinite
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFormallyUnramifiedSchemeNsmulIsUnit
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.FlatFinitePresentation
public import Nyll.SchemeTheory.Fibers.SchemeFibreEndo
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Fibre
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.MultiplicationBaseChange

/-! # Finite flat multiplication over a general base -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian

namespace RelativeGroupLaw

theorem flat_schemeNsmul_iff_fibre
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    [Flat f] [LocallyOfFinitePresentation f] (G : RelativeGroupLaw R f) (n : ℕ) :
    Flat (G.schemeNsmul n) ↔ ∀ s, Flat ((G.fibre s).schemeNsmul n) := by
  simp only [fibre_schemeNsmul_eq_schemeFibreEndo]
  exact ⟨fun flat s => MorphismProperty.of_isPullback
    (isPullback_schemeFibreEndo f _ (G.schemeNsmul_over n) s).flip flat,
    flat_of_locallyOfFinitePresentation_of_forall_flat_schemeFibreEndo f _ (G.schemeNsmul_over n)⟩

theorem flat_schemeNsmul_of_forall_flat_fibre_schemeNsmul
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [Flat f] [LocallyOfFinitePresentation f] (G : RelativeGroupLaw R f) (n : ℕ)
    (hfib : ∀ s : (Spec (CommRingCat.of R) : Scheme.{u}), Flat ((G.fibre s).schemeNsmul n)) :
    Flat (G.schemeNsmul n) :=
  (G.flat_schemeNsmul_iff_fibre n).mpr hfib

theorem flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (n : ℕ) (hfin : IsFinite (L.schemeNsmul n)) :
    Flat (L.schemeNsmul n) := by
  have : Smooth f := hJ.smooth
  refine (L.flat_schemeNsmul_iff_fibre n).mpr fun s =>
    (L.fibre s).flat_schemeNsmul_of_isFinite_of_field
      (abelianSchemePropertyBundle_fibreStr hJ s) n ?_
  exact (L.fibre_schemeNsmul_eq_schemeFibreEndo s n).symm ▸
    (MorphismProperty.of_isPullback (isPullback_schemeFibreEndo f _ (L.schemeNsmul_over n) s).flip
      hfin : IsFinite (schemeFibreEndo f _ (L.schemeNsmul_over n) s))

private theorem finiteOverProper {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (h : X ⟶ X) (w : h ≫ f = f)
    (fibres : ∀ s, LocallyQuasiFinite (schemeFibreEndo f h w s)) : IsFinite h := by
  have : IsProper (h ≫ f) := w.symm ▸ (inferInstance : IsProper f)
  have : IsProper h := IsProper.of_comp _ f
  have := locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo f h w fibres
  exact IsFinite.of_isProper_of_locallyQuasiFinite h

theorem isFinite_and_flat_schemeNsmul_of_isUnit
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) := by
  have : IsProper f := hJ.proper
  suffices finite : IsFinite (L.schemeNsmul n) from
    ⟨finite, L.flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle hJ n finite⟩
  refine finiteOverProper f _ (L.schemeNsmul_over n) fun s => ?_
  have : Smooth (fibreStr f s) := (abelianSchemePropertyBundle_fibreStr hJ s).smooth
  let ev := ((Spec (CommRingCat.of R)).Γevaluation s).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  have unit : IsUnit (n : baseResidueField s) := (map_natCast ev n) ▸ hn.map ev
  exact (L.fibre_schemeNsmul_eq_schemeFibreEndo s n) ▸
    (L.fibre s).locallyQuasiFinite_schemeNsmul_of_isUnit (L.fibre_mul_comm hcomm s) n unit

end RelativeGroupLaw

end GoodReductionJacobian
