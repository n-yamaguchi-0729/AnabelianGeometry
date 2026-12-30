/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Algebra.Brauer.CyclicNorm
public import Nyll.ClassFieldTheory.Algebra.Brauer.FiniteRepresentative
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Vanishing of the cohomological Brauer group of a finite field -/

@[expose] public section

namespace ClassFieldTheory.Brauer

variable (K : Type*) [Field K] [Finite K]

/-- Finite fields have trivial cohomological Brauer groups. Every class has
a finite cyclic representative, and the norm of the finite extension is
surjective on units. -/
theorem subsingleton_of_finite : Subsingleton (Br K) := by
  have hzero (x : Br K) : x = 0 := by
    obtain ⟨E, y, hy⟩ := exists_finiteInflation_eq x
    have : Finite E := Module.finite_of_finite K
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(E/K))
    let e := continuousRelativeUnitsH2Equiv K E
    obtain ⟨a, ha⟩ := cyclicUnitClass_surjective K E g hg (e y)
    obtain ⟨b, hb⟩ := FiniteField.unitsMap_norm_surjective K E a.toMul
    have hz : cyclicUnitClass K E g hg a = 0 :=
      (cyclicUnitClass_eq_zero_iff_norm K E g hg a.toMul).mpr ⟨b, hb⟩
    have hy0 : y = 0 := e.injective ((ha.symm.trans hz).trans e.map_zero.symm)
    rw [← hy, hy0, map_zero]
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end ClassFieldTheory.Brauer
