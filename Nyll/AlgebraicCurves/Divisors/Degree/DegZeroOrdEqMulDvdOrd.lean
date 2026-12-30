/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
import Mathlib.Data.Finsupp.Defs

/-!
# Divisor exists deg Zero ord eq mul of dvd ord
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Divisor_exists_degZero_ord_eq_mul_of_dvd_ord

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Divisor.exists_degZero_ord_eq_mul_of_dvd_ord {K F : Type*} [Field K]
  [Field F] [Algebra K F] {n : ℕ} (hn : n ≠ 0) [HasPrincipalDivisors K F] {f : F} (hf : f ≠ 0)
    (hdvd : ∀ v : Place K F, (n : ℤ) ∣ v.ord f) :
    ∃ D : Divisor.degZero (K := K) (F := F),
      ∀ v : Place K F, v.ord f = (n : ℤ) * (D : Divisor K F) v := by
  obtain ⟨A, hA, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) (F := F) f hf
  let D : Divisor K F := Finsupp.mapRange (fun z : ℤ => z / (n : ℤ)) (Int.zero_ediv _) A
  have coeff (v : Place K F) : v.ord f = (n : ℤ) * D v := by
    change v.ord f = (n : ℤ) * (A v / (n : ℤ))
    rw [hA v, mul_comm, Int.ediv_mul_cancel (hdvd v)]
  have recover : (n : ℤ) • D = A := by
    ext v
    rw [smul_apply, smul_eq_mul, hA v, coeff v]
  refine ⟨⟨D, Divisor.mem_degZero.mpr ?_⟩, coeff⟩
  have hz := congrArg (fun E : Divisor K F => Divisor.degree E) recover
  change Divisor.degree ((n : ℤ) • D) = Divisor.degree A at hz
  rw [map_zsmul, hdeg, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hn)

end AlgebraicCurves.Divisors.Proofs.Divisor_exists_degZero_ord_eq_mul_of_dvd_ord
end ProofImplementation
