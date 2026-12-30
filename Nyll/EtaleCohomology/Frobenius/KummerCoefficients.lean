/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityBaseMap
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityNaturality
public import Nyll.EtaleCohomology.Classical.KummerPullback
public import Nyll.EtaleCohomology.Classical.RootsOfUnityFrobeniusCoefficient
public import Nyll.EtaleCohomology.Frobenius.ArithmeticComparison
public import Nyll.EtaleFundamentalGroups.Cohomology.KummerPowerCoefficients
public import Nyll.SchemeTheory.Morphisms.FiniteFieldConstantAction
public import Nyll.SchemeTheory.Morphisms.FrobeniusBaseChange
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite Kummer coefficients and inverse arithmetic Frobenius

Multiplication by the field cardinality cancels inverse arithmetic
twisting in the finite Kummer comparison.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open EtaleCohomology.Classical

namespace EtaleCohomology

variable (k K : Type u) [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K]
  {Y : Scheme.{u}} (c : Y ⟶ Spec (.of K))
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

/-- Multiplication by the finite-field cardinality cancels the actual
inverse arithmetic base twist in the original finite Kummer comparison. -/
theorem finiteLevelKummerCohomologyEquiv_baseInverseFrobenius (n i : ℕ)
    (a : finiteLevelCohomology Y ℓ n i) :
    (Fintype.card k) • finiteLevelKummerCohomologyEquiv
        (c ≫ Spec.map (CommRingCat.ofHom
          (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm.toRingHom)) ℓ hℓ n i a =
      finiteLevelKummerCohomologyEquiv c ℓ hℓ n i a := by
  have hn : 0 < ℓ ^ (n + 1) := pow_pos (Fact.out : ℓ.Prime).pos (n + 1)
  have hnK : IsUnit ((ℓ ^ (n + 1) : ℕ) : K) := by
    simpa only [Nat.cast_pow] using hℓ.pow (n + 1)
  simp only [finiteLevelKummerCohomologyEquiv_apply,
    constantRootsOfUnityToKummerKernel_cohomologyBaseMap c
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm.toRingHom hn hnK]
  rw [← map_nsmul, rootsOfUnityCohomology_inverseFrobeniusCoefficient_cancel]

/-- Pullback by an actual inverse-arithmetic semilinear morphism gives
the cardinality-weighted original Kummer pullback in finite coordinates. -/
theorem finiteLevelKummerCohomologyEquiv_inverseArithmetic
    (f : Y ⟶ Y)
    (hf : f ≫ c = c ≫ Spec.map (CommRingCat.ofHom
      (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm.toRingHom))
    (n i : ℕ) (a : finiteLevelCohomology Y ℓ n i) :
    finiteLevelKummerCohomologyEquiv c ℓ hℓ n i
        (finiteLevelCohomologyPullback ℓ f n i a) =
      (Fintype.card k) • etaleRootsOfUnityCohomologyPullback f (ℓ ^ (n + 1)) i
        (finiteLevelKummerCohomologyEquiv c ℓ hℓ n i a) := by
  calc
    _ = (Fintype.card k) • finiteLevelKummerCohomologyEquiv
        (c ≫ Spec.map (CommRingCat.ofHom
          (FiniteField.frobeniusAlgEquivOfAlgebraic k K).symm.toRingHom)) ℓ hℓ n i
            (finiteLevelCohomologyPullback ℓ f n i a) :=
      (finiteLevelKummerCohomologyEquiv_baseInverseFrobenius k K c ℓ hℓ n i
        (finiteLevelCohomologyPullback ℓ f n i a)).symm
    _ = (Fintype.card k) • finiteLevelKummerCohomologyEquiv (f ≫ c) ℓ hℓ n i
        (finiteLevelCohomologyPullback ℓ f n i a) :=
      congrArg (fun d : Y ⟶ Spec (.of K) => (Fintype.card k) •
        finiteLevelKummerCohomologyEquiv d ℓ hℓ n i
          (finiteLevelCohomologyPullback ℓ f n i a)) hf.symm
    _ = _ := congrArg ((Fintype.card k) • ·)
      (finiteLevelKummerCohomologyEquiv_pullback f c ℓ hℓ n i a)

end EtaleCohomology
