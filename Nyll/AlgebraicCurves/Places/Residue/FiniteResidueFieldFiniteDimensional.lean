/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
import StacksFrontier.RingTheory.Valuation.Extension.FundamentalInequality

/-!
# Finite residue extensions under restriction of places

Stacks Project Tag 0ASH gives finiteness for an extension of valuation rings.
The inclusion of restricted places supplies the local map and its residue algebra.
-/

@[expose] public section

namespace AlgebraicCurve.Place

/-- A finite extension of function fields induces a finite extension of residue fields. -/
theorem finite_residueField_of_finiteDimensional {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] (w : Place K F') :
    Module.Finite (w.restrict F).ResidueField w.ResidueField := by
  let placeModule : Module (w.restrict F).ResidueField w.ResidueField := inferInstance
  let A : Type _ := (w.restrict F).toValuationSubring
  let B : Type _ := w.toValuationSubring
  let : Algebra A B := (restrictInclusion F w).toAlgebra
  let : Algebra A F' := ((algebraMap F F').comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B F' := IsScalarTower.of_algebraMap_eq fun a =>
    (coe_restrictInclusion (F := F) (w := w) a).symm
  have : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (restrictInclusion F w))
  have h := (ext_valuation_rings_degree_ineq A B F F' (inferInstance : Module.Finite F F')).1
  have hmodule : IsLocalRing.ResidueField.instModule (R := A) (S := B) = placeModule := by
    apply Module.ext'
    intro a b
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := A) a
    change IsLocalRing.residue B (restrictInclusion F w x) * b =
      restrictResidueMap F w (IsLocalRing.residue A x) * b
    rw [restrictResidueMap_residue]
  change @Module.Finite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) _ _ placeModule
  rw [← hmodule]
  exact h

theorem inertiaDeg_pos_of_finiteDimensional {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] (w : Place K F') : 0 < w.inertiaDeg F := by
  let κ := (w.restrict F).ResidueField
  let : Module.Finite κ w.ResidueField := w.finite_residueField_of_finiteDimensional (F := F)
  change 1 ≤ w.inertiaDeg F
  rw [← Module.finrank_self κ]
  exact LinearMap.finrank_le_finrank_of_injective (f := Algebra.linearMap κ w.ResidueField)
    (algebraMap κ w.ResidueField).injective

end AlgebraicCurve.Place
