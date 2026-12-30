/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.DeterminantTrickCongruence
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.Ring
import StacksFrontier.RingTheory.Idempotents.Lifting

/-!
# Annihilators of idempotents modulo an ideal

An element of a finite algebra that becomes idempotent modulo an extended
ideal admits a monic annihilator reducing to `(X - 1) ^ n * X ^ n`, with
positive `n`. The quotient idempotent condition gives the ideal membership
required by Stacks Tag 09XG.
-/

@[expose] public section

open Polynomial

universe u v

namespace Algebra

/-- An element that is idempotent modulo an extended ideal has a monic
annihilator whose reduction is a product of equal positive powers of
`X - 1` and `X`. -/
theorem exists_monic_annihilator_of_quotient_idempotent
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (I : Ideal R) (b : B)
    (hb : IsIdempotentElem (Ideal.Quotient.mk (I.map (algebraMap R B)) b)) :
    ∃ n ≥ 1, ∃ p : R[X], p.Monic ∧ aeval b p = 0 ∧
      p.map (Ideal.Quotient.mk I) = (X - 1) ^ n * X ^ n := by
  have hb' : b ^ 2 - b ∈ I.map (algebraMap R B) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [pow_two, map_sub, map_mul, sub_eq_zero]
    exact hb.eq
  obtain ⟨n, hn, p, hmonic, hroot, hmap⟩ :=
    _root_.exists_monic_aeval_eq_zero_map_eq_of_sq_sub_mem_map I b hb'
  exact ⟨n, hn, p, hmonic, hroot, hmap.trans (mul_comm _ _)⟩

end Algebra
