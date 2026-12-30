/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleRiemannRoch
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Mathlib.Tactic.Choose

/-! # The places and reduced divisor of the original geometric marks -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus CategoryTheory
open AlgebraicCurves.RelativeDivisors
open scoped BigOperators

namespace AlgebraicGeometry

/-- Distinct sections over an algebraically closed field determine distinct
places of the actual function field. Their reduced divisor has degree equal
to the number of original marked sections. -/
theorem exists_markedSections_placeEmbedding
    {K M : Type u} [Field K] [IsAlgClosed K] [Fintype M] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : M → (Spec (.of K) ⟶ X)) (hσ : ∀ m, σ m ≫ c = 𝟙 _)
    (hDistinct : Function.Injective (fun m => σ m (IsLocalRing.closedPoint K))) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∃ places : M ↪ Place K X.functionField,
      (∀ m, σ m (IsLocalRing.closedPoint K) = pointOfPlace c (places m)) ∧
      let E := Finset.univ.map places
      Divisor.degree (∑ v ∈ E, Finsupp.single v (1 : ℤ)) = (Fintype.card M : ℤ) := by
  classical
  intro fieldAlgebra
  choose places hCenters using
    fun m => exists_markedPolePlace_of_fieldSection c (σ m) (hσ m)
  have hInj : Function.Injective places := by
    intro a b hab
    apply hDistinct
    exact (hCenters a).trans ((congrArg (pointOfPlace c) hab).trans (hCenters b).symm)
  let embedding : M ↪ Place K X.functionField := ⟨places, hInj⟩
  refine ⟨embedding, hCenters, ?_⟩
  have : IsCurveOver K X.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one c (RingEquiv.refl _) (fun _ => rfl)
  have hDeg (v : Place K X.functionField) : v.deg = 1 :=
    IsCurveOver.deg_eq_one_of_isAlgClosed v
  simp only [map_sum, Divisor.degree_single, hDeg, Nat.cast_one, mul_one,
    Finset.sum_const, nsmul_one, Finset.card_map, Finset.card_univ]

end AlgebraicGeometry
