/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineEulerCharacteristicConstancy
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineFibreCechRank
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverPullbackSndSpecMapAlgebraOfHom

/-! # Openness of fibrewise algebraic equivalence -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry

open scoped TensorProduct

namespace AlgebraicGeometry.RelPicard

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (t : T ⟶ Spec (.of R))

/-- Local constancy on a chart gives a neighbourhood of agreement for two line bundles.
The comparison cover is common to the bundles and may depend on the geometric point. -/
theorem equalEulerNeighbourhood [IsLocallyNoetherian T] [IsProper c] [Flat c]
    (V : C.TwoAffineOpenCover) {M N : (pullback c t).Modules}
    (m : Scheme.Modules.IsInvertible M) (n : Scheme.Modules.IsInvertible N) (x : T)
    (equal : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T),
      Set.range s ⊆ {x} → ∀ W, fibreEulerOn c t M s W = fibreEulerOn c t N s W) :
    ∃ U : Set T, IsOpen U ∧ x ∈ U ∧
      ∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ T), s (IsLocalRing.closedPoint k) ∈ U →
        ∃ W, fibreEulerOn c t M s W = fibreEulerOn c t N s W := by
  obtain ⟨U, a, op, xu, u⟩ := localFibreEuler c t V m x
  obtain ⟨B, b, op', xb, v⟩ := localFibreEuler c t V n x
  let K := AlgebraicClosure (T.residueField x)
  let s := Scheme.TwoAffineOpenCover.specMap (T.residueField x) K ≫ T.fromSpecResidueField x
  have all (p) : s p = x :=
    (Scheme.Hom.comp_apply _ _ p).trans (Scheme.fromSpecResidueField_apply x _)
  have image : Set.range s ⊆ {x} := by
    rintro _ ⟨p, rfl⟩
    exact all p
  obtain ⟨⟨W⟩, hu⟩ := u K s (by erw [all]; exact xu)
  have hv := (v K s (by erw [all]; exact xb)).2 W
  have eq := (hu W).symm.trans ((equal K s image W).trans hv)
  refine ⟨U ∩ B, op.inter op', ⟨xu, xb⟩, ?_⟩
  rintro L _ z ⟨zu, zb⟩
  obtain ⟨⟨A⟩, hA⟩ := u L z zu
  exact ⟨A, (hA A).trans (eq.trans ((v L z zb).2 A).symm)⟩

/-- On a smooth geometrically integral curve the Euler comparison with the unit detects
algebraic equivalence to zero. -/
theorem fibreEulerCriterion [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {M : (pullback c t).Modules} (line : Scheme.Modules.IsInvertible M)
    {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ T)
    (V : (pullback (pullback.snd c t) s).TwoAffineOpenCover) :
    IsAlgEquivZero (fibreAt c t s) (fibreModule c t s M) ↔
      fibreEulerOn c t M s V = fibreEulerOn c t (𝟙_ _) s V := by
  have : IsIntegral (pullback (pullback.snd c t) s) := pullback_of_geometrically
    (inferInstance : GeometricallyIntegral (pullback.snd c t)).geometrically_isIntegral k s
  have : IsProper (fibreAt c t s) := by unfold fibreAt; infer_instance
  have : SmoothOfRelativeDimension 1 (pullback.snd c t) :=
    SmoothOfRelativeDimension.pullback_snd 1 c t
  have : SmoothOfRelativeDimension 1 (fibreAt c t s) :=
    SmoothOfRelativeDimension.pullback_snd 1 (pullback.snd c t) s
  have eq := Scheme.TwoAffineOpenCover.eulerChar_sectionsOf_congr (fibreAt c t s) V
    (Scheme.Modules.pullbackUnitIso (pullback.fst (pullback.snd c t) s))
  exact (isAlgEquivZero_iff_eulerChar_sectionsOf_eq k (fibreAt c t s) (fibreModule c t s M)
    (line.pullback (pullback.fst (pullback.snd c t) s)) V).trans ⟨fun h => h.trans eq.symm,
      fun h => h.trans eq⟩

theorem isOpen_setOf_isAlgEquivZero_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (L : RigidifiedLineBundle c ε t) :
    IsOpen {x : T | ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L)} := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨U, op, here, cmp⟩ := equalEulerNeighbourhood c t (h𝔉 0).choose.twoAffineOpenCover
    L.isInvertible (Scheme.Modules.IsInvertible.unit _) x
    (fun k _ _ s h W => (fibreEulerCriterion c t L.isInvertible s W).mp (hx k s h))
  refine ⟨U, ?_, op, here⟩
  intro z hz k _ _ s h
  have e : s (IsLocalRing.closedPoint k) = z := h ⟨_, rfl⟩
  obtain ⟨W, eq⟩ := cmp k s (e.symm ▸ hz)
  exact (fibreEulerCriterion c t L.isInvertible s W).mpr eq

end AlgebraicGeometry.RelPicard
