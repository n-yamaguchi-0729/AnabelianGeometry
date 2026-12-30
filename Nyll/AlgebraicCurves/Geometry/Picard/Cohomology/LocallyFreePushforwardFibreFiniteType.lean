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
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.LocallyFreePushforward
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataFiniteH0H1SectionsOf

import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff

/-! # The affine rank criterion for proper flat families with a two-chart cover -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve

theorem rank_of_affine_cover {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} [IsProper c] [Flat c]
    (A : Type u) [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] (F : (pullback c (specMap R A)).Modules)
    (V : (pullback c (specMap R A)).TwoAffineOpenCover)
    (line : Scheme.Modules.IsInvertible F) (n : ℕ)
    (ranks : ∀ (K : Type u) [Field K] [Algebra A K],
      let W := V.pullback (baseChange R c A) K
      let S := W.sectionsOf (fibreAt c (specMap R A) (specMap A K))
        (fibreModule c (specMap R A) (specMap A K) F)
      Subsingleton S.H1 ∧ Module.finrank K S.H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward
      (baseChange R c A)).obj F) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  let π := baseChange R c A
  refine Scheme.Modules.isLocallyFreeOfRank_pushforward_of_twoAffineOpenCover
    π V F line.exists_trivialization ?_ n ranks
  exact (OModulePresheaf.cechFinite_toOrderedAffineCover_iff _ _).mp
    (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial π F line.exists_trivialization
      V.toOrderedAffineCover)

theorem isLocallyFreeOfRank_pushforward_of_forall_fibre_of_finiteType_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (F : (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A)))).Modules)
    (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
      (𝒲 : (pullback
        (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A)))) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s)
        (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s)
          (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A))) s F)).H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n
      ((Scheme.Modules.pushforward
        (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A))))).obj F) :=
  rank_of_affine_cover (c := c) A F (𝒱.pullback c A) hF n fun K _ _ =>
    hfib K (specMap A K) ((𝒱.pullback c A).pullback (baseChange R c A) K)

theorem rank_on_chart {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} [IsProper c] [SmoothOfRelativeDimension 1 c]
    {ε : SchemeHomOver (𝟙 _) c} (atlas : FiniteMapData c ε) (A : Type u) [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] (F : (pullback c (specMap R A)).Modules)
    (line : Scheme.Modules.IsInvertible F) (n : ℕ)
    (ranks : ∀ (K : Type u) [Field K] [Algebra A K],
      let W := (atlas.baseChangeData A).twoAffineOpenCover.pullback (baseChange R c A) K
      let S := W.sectionsOf (fibreAt c (specMap R A) (specMap A K))
        (fibreModule c (specMap R A) (specMap A K) F)
      Subsingleton S.H1 ∧ Module.finrank K S.H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward
      (baseChange R c A)).obj F) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  exact rank_of_affine_cover (c := c) A F (atlas.baseChangeData A).twoAffineOpenCover line n ranks

theorem isLocallyFreeOfRank_pushforward_of_forall_fibre_of_finiteType
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] (ε : SchemeHomOver (𝟙 _) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (F : (pullback c (specMap R A)).Modules)
    (hF : Scheme.Modules.IsInvertible F) (n : ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ Spec (.of A))
      (W : (pullback (baseChange R c A) s).TwoAffineOpenCover),
      let S := W.sectionsOf (fibreAt c (specMap R A) s) (fibreModule c (specMap R A) s F)
      Subsingleton S.H1 ∧ Module.finrank k S.H0 = n) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward
      (baseChange R c A)).obj F) := by
  obtain ⟨atlas, _⟩ := h𝔉 0
  exact rank_on_chart atlas A F hF n fun K _ _ => hfib K (specMap A K)
    ((atlas.baseChangeData A).twoAffineOpenCover.pullback (baseChange R c A) K)

end AlgebraicGeometry.RelPicard
