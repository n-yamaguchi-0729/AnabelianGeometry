/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSubsingletonH1SectionsOfSubsingletonH1
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreFinrankH0EqSubsingletonH1Iff

/-! # Vanishing of first cohomology over chart residue fields -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

private theorem factor_residue {X T : Scheme.{u}} (j : X ⟶ T)
    [IsOpenImmersion j] (p : X) {k : Type u} [Field k]
    (φ : T.residueField (j p) ⟶ CommRingCat.of k) :
    Spec.map (inv (j.residueFieldMap p) ≫ φ) ≫ X.fromSpecResidueField p ≫ j =
      Spec.map φ ≫ T.fromSpecResidueField (j p) := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
    ← Spec.map_comp, IsIso.hom_inv_id_assoc]

/-- A field-valued point over a prime of an open chart factors through its residue field.
Use the scheme residue-field isomorphisms to obtain the algebra structure. -/
theorem point_over_open_prime {A : Type u} [CommRing A] {T : Scheme.{u}}
    (j : Spec (.of A) ⟶ T) [IsOpenImmersion j] (p : PrimeSpectrum A)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ T) (e : s (IsLocalRing.closedPoint k) = j p) :
    ∃ (_ : Algebra p.asIdeal.ResidueField k),
      s = specMap p.asIdeal.ResidueField k ≫ specMap A p.asIdeal.ResidueField ≫ j := by
  let α := Scheme.SpecToEquivOfField k T
  have h : (α s).1 = j p := e
  obtain ⟨φ, eq⟩ : ∃ φ : T.residueField (j p) ⟶ CommRingCat.of k,
      Spec.map φ ≫ T.fromSpecResidueField (j p) = s := by
    rw [← h]
    exact ⟨(α s).2, α.symm_apply_apply s⟩
  have iso : IsIso (j.residueFieldMap p) := by
    exact inferInstanceAs (IsIso (j.residueFieldMap (show ↥(Spec (.of A)) from p)))
  let g := (Scheme.Spec.residueFieldIso (.of A) p).inv ≫ inv (j.residueFieldMap p) ≫ φ
  refine ⟨g.hom.toAlgebra, ?_⟩
  change s = Spec.map g ≫ Spec.map (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField)) ≫ j
  dsimp only [g]
  have base := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of A) p
  rw [Spec.map_comp, Category.assoc, ← Category.assoc _ _ j]
  erw [base, factor_residue, eq]

/-- Check first cohomology at any one field over the chart prime. -/
theorem chart_vanishing_iff
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : (pullback c t).Modules) (hM :
      Scheme.Modules.IsInvertible M)
    {A : Type u} [CommRing A] (j : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion j]
    {CA : Scheme.{u}} (πA : CA ⟶ Spec (CommRingCat.of A)) (g' : CA ⟶ pullback c t)
    (hcart : IsPullback g' πA (pullback.snd c t) j)
    (𝒱 : CA.TwoAffineOpenCover) (𝔭 : PrimeSpectrum A)
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (hs : s.base (IsLocalRing.closedPoint k) = j.base 𝔭)
    : (∀ W : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
        Subsingleton (W.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1) ↔
    Subsingleton ((𝒱.pullback πA 𝔭.asIdeal.ResidueField).sectionsOf
        (pullback.snd πA (Scheme.TwoAffineOpenCover.specMap A 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (pullback.fst πA (Scheme.TwoAffineOpenCover.specMap A
          𝔭.asIdeal.ResidueField))).obj
          ((Scheme.Modules.pullback g').obj M))).H1 := by
  obtain ⟨alg, rfl⟩ := point_over_open_prime j 𝔭 s hs
  let r := specMap A 𝔭.asIdeal.ResidueField
  let y := r ≫ j
  obtain ⟨U, -, ⟨compare⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c t M y (pullback.snd πA r) _ ((IsPullback.of_hasPullback πA r).paste_horiz hcart)
    _ ((Scheme.Modules.pullbackComp (pullback.fst πA r) g').app M) (𝒱.pullback πA _)
  obtain ⟨V, -, transfer⟩ := exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff
    c t M hM y U k
  refine Iff.trans ?_ (transfer.trans compare.toEquiv.subsingleton_congr.symm)
  refine ⟨fun h => h V, fun v W => ?_⟩
  have sep : IsSeparated (fibreAt c t (specMap 𝔭.asIdeal.ResidueField k ≫ y)) := by
    unfold fibreAt
    infer_instance
  exact @Scheme.TwoAffineOpenCover.subsingleton_H1_sectionsOf_of_subsingleton_H1
    k inferInstance _ _ sep _ (hM.pullback _).exists_trivialization W V v

theorem subsingleton_H1_fibre_of_subsingleton_H1_residueField_chart
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : (pullback c t).Modules) (hM :
      Scheme.Modules.IsInvertible M)
    {A : Type u} [CommRing A] (j : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion j]
    {CA : Scheme.{u}} (πA : CA ⟶ Spec (CommRingCat.of A)) (g' : CA ⟶ pullback c t)
    (hcart : IsPullback g' πA (pullback.snd c t) j)
    (𝒱 : CA.TwoAffineOpenCover) (𝔭 : PrimeSpectrum A)
    (hO : Subsingleton ((𝒱.pullback πA 𝔭.asIdeal.ResidueField).sectionsOf
            (pullback.snd πA (Scheme.TwoAffineOpenCover.specMap A 𝔭.asIdeal.ResidueField))
            ((Scheme.Modules.pullback (pullback.fst πA (Scheme.TwoAffineOpenCover.specMap A
              𝔭.asIdeal.ResidueField))).obj
              ((Scheme.Modules.pullback g').obj M))).H1)
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (hs : s.base (IsLocalRing.closedPoint k) = j.base 𝔭)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover) :
    Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 :=
  (chart_vanishing_iff c t M hM j πA g' hcart 𝒱 𝔭 s hs).mpr hO 𝒲

end AlgebraicGeometry.RelPicard
