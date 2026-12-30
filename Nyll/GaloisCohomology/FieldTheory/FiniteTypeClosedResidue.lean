/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedModel
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Finiteness.Cardinality
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeSpreadingOut.ArithmeticPoints
import StacksFrontier.RingTheory.Jacobson.FiniteTypeIntMaximal

/-!
# Finite residue fields of arithmetic models

A field finitely generated as an integer algebra is finite. Consequently,
every maximal residue field of an arithmetic affine model is finite.
-/

@[expose] public section

namespace FieldTheory

universe u

/-- A field finitely generated as a ring is finite. -/
theorem finite_of_finiteType_int
    (K : Type u) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  have : IsJacobsonRing ℤ := int_isJacobsonRing
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact AlgebraicGeometry.HodgeSpreadingOut.finite_of_moduleFinite_int K

/-- A closed point of a finite-type integer algebra has a finite residue field. -/
theorem finite_quotient_of_finiteType_int
    (A : Type u) [CommRing A] [Algebra.FiniteType ℤ A]
    (m : Ideal A) [m.IsMaximal] : Finite (A ⧸ m) :=
  _root_.finite_quotient_of_isMaximal_of_finiteType_int (R := A) m

end FieldTheory
