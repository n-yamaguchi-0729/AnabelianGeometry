/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# Trace as the last power-basis coordinate

Dividing by the derivative of the minimal polynomial pairs an element
with the last vector in the dual basis. Applying this to a polynomial of
degree below the extension degree extracts its top possible coefficient.
-/

public section

open Polynomial Algebra

namespace PowerBasis

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] (b : PowerBasis K L)

theorem trace_div_derivative_eq_repr (x : L) (j : Fin b.dim) (last : j.val = b.dim - 1) :
    Algebra.trace K L (x / aeval b.gen (derivative (minpoly K b.gen))) = b.basis.repr x j := by
  have top : (minpolyDiv K b.gen).natDegree = j.val := by
    rw [natDegree_minpolyDiv, b.natDegree_minpoly, last]
  have pair := b.basis.traceDual.traceDual_repr_apply x j
  rw [Module.Basis.traceDual_traceDual, Algebra.traceForm_apply,
    Module.Basis.traceDual_powerBasis_eq, ← top,
    (minpolyDiv_monic b.isIntegral_gen).coeff_natDegree, mul_one_div] at pair
  exact pair.symm

theorem trace_pow_div_derivative (i j : Fin b.dim) (last : j.val = b.dim - 1) :
    Algebra.trace K L (b.gen ^ i.val / aeval b.gen (derivative (minpoly K b.gen))) =
      if i = j then 1 else 0 := by
  rw [b.trace_div_derivative_eq_repr _ j last, ← b.basis_eq_pow, b.basis.repr_self,
    Finsupp.single_apply]
  simp only [eq_comm (a := j)]

theorem trace_aeval_div_derivative {c : K[X]} (hc : c.natDegree < b.dim) :
    Algebra.trace K L (aeval b.gen c / aeval b.gen (derivative (minpoly K b.gen))) =
      c.coeff (b.dim - 1) := by
  let j : Fin b.dim := ⟨b.dim - 1, Nat.sub_lt (Nat.zero_lt_of_lt hc) one_pos⟩
  have expansion : aeval b.gen c = ∑ i : Fin b.dim, c.coeff i.val • b.gen ^ i.val := by
    rw [aeval_eq_sum_range' hc, Fin.sum_univ_eq_sum_range (fun i => c.coeff i • b.gen ^ i)]
  rw [expansion, Finset.sum_div, map_sum]
  have term (i : Fin b.dim) :
      Algebra.trace K L ((c.coeff i.val • b.gen ^ i.val) /
        aeval b.gen (derivative (minpoly K b.gen))) =
        c.coeff i.val * (if i = j then 1 else 0) := by
    rw [div_eq_mul_inv, smul_mul_assoc, ← div_eq_mul_inv, map_smul, smul_eq_mul,
      b.trace_pow_div_derivative i j rfl]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ ne => by
    rw [term, ite_eq_right ne, mul_zero]), term, ite_eq_left rfl, mul_one]

end PowerBasis
