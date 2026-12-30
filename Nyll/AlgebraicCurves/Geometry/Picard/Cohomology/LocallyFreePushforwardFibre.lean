/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.LocallyFreePushforwardFibreFiniteType
public import Nyll.SchemeTheory.Modules.Functoriality.LocallyFreePushforwardPullback
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverPullbackSndSpecMapAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFiniteTypeAlgebraOfHom
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf

/-! # Local freeness by pasting the chart and fibre squares -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve

theorem isLocallyFreeOfRank_pushforward_of_forall_fibre_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n
      ((Scheme.Modules.pushforward (pullback.snd c t)).obj F) := by
  apply Scheme.Modules.isLocallyFreeOfRank_pushforward_of_forall_exists_isPullback
  intro y
  obtain ⟨W, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset (X := T) (x := y) (U := ⊤) trivial
  let : Algebra R Γ(T, W) := Scheme.TwoAffineOpenCover.algebraOfHom t W
  have : Algebra.FiniteType R Γ(T, W) :=
    Scheme.TwoAffineOpenCover.finiteType_algebraOfHom t W aff
  let π := baseChange R c Γ(T, W)
  obtain ⟨u, sq, _⟩ :=
    Scheme.TwoAffineOpenCover.exists_isPullback_snd_specMap_algebraOfHom c t W aff
  refine ⟨W, mem, _, _, aff.isoSpec.symm, π, u, sq,
    rank_of_affine_cover (c := c) Γ(T, W) _ (𝒱.pullback c Γ(T, W)) (hF.pullback u) n ?_⟩
  intro K _ _
  let s := specMap Γ(T, W) K
  let V := (𝒱.pullback c Γ(T, W)).pullback π K
  have fibre := (IsPullback.of_hasPullback π s).paste_horiz sq
  obtain ⟨U, ⟨h₀⟩, ⟨h₁⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
    c t F (s ≫ aff.fromSpec) (pullback.snd π s) _ fibre _
    ((Scheme.Modules.pullbackComp (pullback.fst π s) u).app F) V
  obtain ⟨vanish, rank⟩ := hfib K (s ≫ aff.fromSpec) U
  exact ⟨h₁.toEquiv.subsingleton, h₀.finrank_eq.trans rank⟩

theorem isLocallyFreeOfRank_pushforward_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec
      (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward
      (pullback.snd c t)).obj F) := by
  obtain ⟨atlas, _⟩ := h𝔉 0
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  exact isLocallyFreeOfRank_pushforward_of_forall_fibre_of_twoAffineOpenCover
    R c atlas.twoAffineOpenCover t F hF n hfib

end AlgebraicGeometry.RelPicard
