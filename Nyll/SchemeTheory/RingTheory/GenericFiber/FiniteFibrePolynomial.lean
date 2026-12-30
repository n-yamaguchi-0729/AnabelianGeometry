/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # Specialization of a minimal polynomial over a normal domain -/

@[expose] public section

namespace Algebra.FiniteFibre

open Polynomial

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra K A] [Algebra K B]

/-- Points with values in a test algebra lying above the specified constant point. -/
abbrev Points (B : Type*) [CommRing B] [Algebra A B] [Algebra K B]
    (q : A →ₐ[K] K) (D : Type*) [CommRing D] [Algebra K D] :=
  {f : B →ₐ[K] D // ∀ a, f (algebraMap A B a) = algebraMap K D (q a)}

/-- Each coordinate on the fibre satisfies the specialization of its integral equation,
including on points with nonreduced test algebra. -/
theorem aeval_specialization (q : A →ₐ[K] K) {D : Type*} [CommRing D] [Algebra K D]
    (x : Points B q D) (b : B) :
    aeval (x.val b) ((minpoly A b).map q.toRingHom) = 0 := by
  have h : (algebraMap K D).comp q.toRingHom =
      x.val.toRingHom.comp (algebraMap A B) := RingHom.ext fun a => (x.property a).symm
  exact (map_aeval_eq_aeval_map h (minpoly A b) b).symm.trans
    (by rw [minpoly.aeval, map_zero])

variable (L E : Type*) [Field L] [Field E] [Algebra A L] [IsFractionRing A L]
  [Algebra A E] [Algebra B E] [Algebra L E] [IsScalarTower A L E] [IsScalarTower A B E]
  [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [Module.Finite A B] [Module.Finite L E]

omit [Algebra K B] in
/-- The degree stays bounded by the generic degree even where the finite module
has not been shown to be free. -/
theorem specialization_bound (q : A →ₐ[K] K) (b : B) :
    ((minpoly A b).map q.toRingHom).natDegree ≤ Module.finrank L E := by
  have hi : IsIntegral A b := _root_.IsIntegral.of_finite A b
  rw [(minpoly.monic hi).natDegree_map, ← (minpoly.monic hi).natDegree_map (algebraMap A L),
    ← minpoly.isIntegrallyClosed_eq_field_fractions L E hi]
  exact minpoly.natDegree_le _

end Algebra.FiniteFibre
