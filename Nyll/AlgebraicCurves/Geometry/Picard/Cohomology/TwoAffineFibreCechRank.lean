/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Equalizer
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv
public import Mathlib.Util.WithWeakNamespace
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.SubsingletonH1FibreSubsingletonH1ResidueFieldChart
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreFinrankH0EqFinrankH1Eq
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Fibre ranks via a single calculation over the chart residue field -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

namespace AlgebraicGeometry.RelPicard

theorem exists_twoAffineOpenCover_fibre_finrank_eq_finrank_cechDiff_baseChange_residueField
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {A : Type u} [CommRing A] (j : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion j]
    {CA : Scheme.{u}} (πA : CA ⟶ Spec (CommRingCat.of A)) (g' : CA ⟶ pullback c t)
    (hcart : IsPullback g' πA (pullback.snd c t) j)
    (𝒱 : CA.TwoAffineOpenCover) (𝔭 : PrimeSpectrum A)
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (hs : s.base (IsLocalRing.closedPoint k) = j.base 𝔭) :
    ∃ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
      ∀ (M : (pullback c t).Modules), Scheme.Modules.IsInvertible M →
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 =
          Module.finrank 𝔭.asIdeal.ResidueField
            (LinearMap.ker ((𝒱.sectionsOf πA ((Scheme.Modules.pullback g').obj
              M)).cechDiff.baseChange
              𝔭.asIdeal.ResidueField)) ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 =
          Module.finrank 𝔭.asIdeal.ResidueField
            ((𝔭.asIdeal.ResidueField ⊗[A] (𝒱.sectionsOf πA
              ((Scheme.Modules.pullback g').obj M)).M01) ⧸
              LinearMap.range ((𝒱.sectionsOf πA ((Scheme.Modules.pullback g').obj
                M)).cechDiff.baseChange
                𝔭.asIdeal.ResidueField)) := by
  obtain ⟨alg, rfl⟩ := point_over_open_prime j 𝔭 s hs
  let r := Scheme.TwoAffineOpenCover.specMap A 𝔭.asIdeal.ResidueField
  let y := r ≫ j
  obtain ⟨φ, snd, _, compare⟩ :=
    Scheme.Modules.exists_iso_pullback_of_isPullback (pullback.snd c t) πA g' j hcart r
  let V := 𝒱.pullback πA 𝔭.asIdeal.ResidueField
  let N := SheafOfModules.unit (pullback πA r).ringCatSheaf
  obtain ⟨U, left, right, _, _⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t y) (pullback.snd πA r) φ snd V N ((Scheme.Modules.pullback φ.hom).obj N)
    (Iso.refl _)
  obtain ⟨W, dim⟩ := exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq c t y U k
  refine ⟨W, fun M line => ?_⟩
  obtain ⟨iso⟩ := compare M
  obtain ⟨U', l, h, ⟨a⟩, ⟨b⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t y) (pullback.snd πA r) φ snd V _ _ iso
  obtain rfl : U' = U := Scheme.TwoAffineOpenCover.cover_ext
    (l.trans left.symm) (h.trans right.symm)
  obtain ⟨⟨one⟩, ⟨zero⟩, _⟩ := 𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial
    πA _ (line.pullback g').exists_trivialization 𝔭.asIdeal.ResidueField
  let d := (𝒱.sectionsOf πA ((Scheme.Modules.pullback g').obj M)).cechDiff
  exact ⟨(dim M line).1.trans (a.trans zero).finrank_eq,
    (dim M line).2.trans
      ((b.trans one).trans (d.cokernelBaseChangeEquiv 𝔭.asIdeal.ResidueField).symm).finrank_eq⟩

end AlgebraicGeometry.RelPicard
