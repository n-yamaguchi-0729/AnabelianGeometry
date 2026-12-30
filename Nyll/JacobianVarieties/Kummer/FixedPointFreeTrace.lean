/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.RationalPointExistence
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.FrobeniusGraphIntersection
public import Nyll.JacobianVarieties.Kummer.CurveLefschetzTrace

/-!
# The Lefschetz number of a fixed-point-free endomorphism

Over an algebraically closed field a nonempty fixed scheme has a rational
point. Its absence makes the graph–diagonal ideal the unit ideal, whose
Cartier modulus vanishes. The curve trace formula applies in all
characteristics, without a transversality condition.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open EtaleCohomology.Classical

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
  (v : M.C ⟶ M.C) (hv : v ≫ M.toBase = M.toBase)
  (hfree : ∀ ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase, ε.val ≫ v ≠ ε.val)

include hfree

/-- A fixed-point-free endomorphism has empty graph–diagonal intersection. -/
theorem diagonalIdeal_comap_graphOver_eq_top_of_fixedPointFree :
    (graphOver M.toBase (𝟙 M.C) (Category.id_comp M.toBase)).ker.comap
      (graphOver M.toBase v hv) = ⊤ := by
  rw [diagonalIdeal_comap_graphOver_eq_equalizer_ker, Scheme.Hom.ker_eq_top_iff_isEmpty]
  let E : Scheme.{u} := equalizer v (𝟙 M.C)
  let i : E ⟶ M.C := equalizer.ι v (𝟙 M.C)
  have : IsClosedImmersion i := equalizer_graphOver_isClosedImmersion M.toBase v hv
  have : JacobsonSpace E := LocallyOfFiniteType.jacobsonSpace (i ≫ M.toBase)
  refine ⟨fun z => ?_⟩
  have : Nonempty E := ⟨z⟩
  obtain ⟨p, _, hp⟩ := nonempty_inter_closedPoints
    (X := E) Set.univ_nonempty isOpen_univ.isLocallyClosed
  let q := (pointEquivClosedPoint (i ≫ M.toBase)).symm ⟨p, hp⟩
  let ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase :=
    ⟨q.val ≫ i, (Category.assoc _ _ _).trans q.property⟩
  have hi : i ≫ v = i := (equalizer.condition v (𝟙 M.C)).trans (Category.comp_id i)
  apply hfree ε
  change (q.val ≫ i) ≫ v = q.val ≫ i
  rw [Category.assoc, hi]

include hℓ hv in
/-- The alternating trace on rational étale cohomology of a fixed-point-free
endomorphism of a proper smooth curve is zero. -/
theorem alternatingTrace_eq_zero_of_fixedPointFree :
    LinearMap.trace ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 0)
        (rationalEllAdicCohomologyPullback ℓ v 0) -
      LinearMap.trace ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 1)
        (rationalEllAdicCohomologyPullback ℓ v 1) +
      LinearMap.trace ℚ_[ℓ] (rationalEllAdicCohomology ℓ M.C 2)
        (rationalEllAdicCohomologyPullback ℓ v 2) = 0 := by
  let : Algebra K M.C.functionField := (baseToFunctionField M.toBase).toAlgebra
  let N := literalCurveModel M.toBase
  let I : M.C.IdealSheafData :=
    (graphOver M.toBase (𝟙 M.C) (Category.id_comp M.toBase)).ker.comap
      (graphOver M.toBase v hv)
  have ht : I = ⊤ :=
    M.diagonalIdeal_comap_graphOver_eq_top_of_fixedPointFree v hv hfree
  have hI : I.IsInvertible := by
    rw [ht]
    exact Scheme.IdealSheafData.isInvertible_top
  have hz : N.cartierModulus I hI = 0 := by
    apply Finsupp.ext
    intro w
    apply (N.cartierModulus_eq_zero_iff I hI w).mpr
    rw [ht]
    exact fun h => h
  calc
    _ = ((N.cartierModulus I hI).degree : ℚ_[ℓ]) :=
      (lefschetz_trace_formula M.toBase ℓ hℓ v hv hI).symm
    _ = 0 := by rw [hz, Modulus.degree_zero, Int.cast_zero]

end AlgebraicCurve.CurveModel
