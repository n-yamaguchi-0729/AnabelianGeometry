/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Etale.EtaleSplitting
public import Nyll.SchemeTheory.FiniteEtale.Geometry
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootExtraction

/-!
# Actual finite étale covers extracting roots of units

The cover is the spectrum of the actual quotient R[T]/(T^n-u).
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Polynomial

namespace EtaleCohomology

/-- The actual algebra used to extract an nth root of a unit. -/
abbrev kummerRootAlgebra {R : Type u} [CommRing R] (n : ℕ) (a : Rˣ) : Type u :=
  AdjoinRoot (X ^ n - C (a : R))

/-- The actual root cover is finite étale when n is invertible. -/
theorem kummerRootCover_isFiniteEtale {R : Type u} [CommRing R]
    (n : ℕ) (a : Rˣ) (hn : IsUnit (n : R)) :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom
      (algebraMap R (kummerRootAlgebra n a)))) := by
  rw [IsFiniteEtale.SpecMap_iff]
  change (algebraMap R (kummerRootAlgebra n a)).FiniteEtale
  rw [RingHom.finiteEtale_algebraMap_iff]
  exact AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit n (a : R) hn a.isUnit

end EtaleCohomology
