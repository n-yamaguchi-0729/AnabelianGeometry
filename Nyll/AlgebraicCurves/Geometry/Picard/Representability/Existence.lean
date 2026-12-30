/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataLeIsUnit
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurvePolynomialIsUnitAevalImpEtaleLevelSet
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.FiniteEtaleHasChartSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.FiniteProjPicardRepresentabilityAlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field
public import StacksFrontier.RingTheory.Flat.ReducedFibres
public import StacksFrontier.RingTheory.Smooth.Reduced

/-! # Descent of the degree-zero Picard scheme from an étale system of charts -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.SmoothProperCurve NeronModelInfra
  GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

/-- The chart construction may take place over any finite faithfully flat étale algebra. -/
theorem representsFromEtaleCharts
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of R)} [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 _) c}
    (maps : ∀ m : ℕ, ∃ F : FiniteMapData c ε, m ≤ F.m)
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S]
    [Module.FaithfullyFlat R S] [IsNoetherianRing S]
    {n g r : ℕ} (bound : 2 * g < r)
    {γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 _) (baseChange R c S)}
    (charts : HasChartSections (baseChange R c S) γ) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  have supply (m : ℕ) :
      ∃ G : FiniteMapData (baseChange R c S) (sectionBaseChange S ε), m ≤ G.m := by
    obtain ⟨F, large⟩ := maps m
    exact ⟨F.baseChangeData S, large⟩
  have : _root_.IsReduced S := Algebra.isReduced_of_smooth R S
  obtain ⟨P, ⟨rep⟩, smooth, proper, conn⟩ :=
    exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced
      S _ _ supply n g r bound γ charts
  obtain ⟨D, repr, hs, hp, hc, _⟩ :=
    exists_representsRelSubPic_of_finite_etale_descent_of_finiteMapData
      R c ε maps S P rep smooth proper conn
      (exists_isAffineOpen_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
        S _ _ supply P rep smooth proper conn)
  exact ⟨D, repr, hs, hp, hc⟩

theorem exists_representsRelSubPic_of_local_finiteMapData
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : FiniteMapData c ε, m₀ ≤ 𝔉.m ∧ 𝔉.LevelSetsGenericallyEtale) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  obtain ⟨S, _, _, _, _, _, _, n, g, r, bound, γ, charts⟩ :=
    exists_finite_etale_hasChartSections_of_finiteMapData R c ε h𝔉
  refine representsFromEtaleCharts (c := c) (ε := ε) ?_ S (n := n) bound (γ := γ) charts
  intro m
  exact ⟨(h𝔉 m).choose, (h𝔉 m).choose_spec.1⟩

theorem exists_representsRelSubPic_of_field (K : Type u) [Field K]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c) :
    ∃ D : RelativePic0Designation K c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  have etale (F : FiniteMapData c ε) (unit : IsUnit (F.m : K)) :
      F.LevelSetsGenericallyEtale :=
    exists_polynomial_isUnit_aeval_imp_etale_levelSet K c ε F.U F.isAffineOpen_U F.mem_U_iff
      F.f F.m unit F.levelSet_free
  refine exists_representsRelSubPic_of_local_finiteMapData K c ε fun m => ?_
  exact (exists_finiteMapData_le_isUnit K c ε m).imp fun F h => ⟨h.1, etale F h.2⟩

end AlgebraicGeometry.RelPicard
