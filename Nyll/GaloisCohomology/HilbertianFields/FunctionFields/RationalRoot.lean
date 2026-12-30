/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Degree bounds for rational roots

If an equation has coefficients of degree at most `n` in a transcendental
generator, its nonzero constant and leading coefficients bound the numerator
and denominator of each rational root.
-/

@[expose] public section

namespace HilbertianFields.FunctionFields

open Polynomial IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {t z : L}

/-- A root in a simple rational function field of a polynomial with nonzero
constant term admits a fraction representation with uniformly bounded degrees. -/
theorem exists_fraction_of_root (ht : Transcendental K t)
    (hL : adjoin K {t} = ⊤) {P : Polynomial (Polynomial K)} {n : ℕ}
    (hd : ∀ j, (P.coeff j).natDegree ≤ n) (h0 : P.coeff 0 ≠ 0)
    (hz : eval₂ (aeval (R := K) t).toRingHom z P = 0) :
    ∃ a b : Polynomial K, a.natDegree ≤ n ∧ b.natDegree ≤ n ∧
      z = aeval t a / aeval t b := by
  let : Algebra (Polynomial K) L := (aeval (R := K) t).toRingHom.toAlgebra
  have : FaithfulSMul (Polynomial K) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp ht)
  have : IsFractionRing (Polynomial K) L := by
    apply IsFractionRing.of_field
    intro x
    exact (mem_adjoin_simple_iff K x).mp (by rw [hL]; exact mem_top)
  have hp : P ≠ 0 := fun h ↦ h0 (by rw [h, coeff_zero])
  have he : aeval z P = 0 := hz
  refine ⟨IsFractionRing.num (Polynomial K) z, IsFractionRing.den (Polynomial K) z,
    (natDegree_le_of_dvd (num_dvd_of_is_root he) h0).trans (hd 0), ?_,
    (IsFractionRing.mk'_num_den' (Polynomial K) z).symm⟩
  exact (natDegree_le_of_dvd (den_dvd_of_is_root he) (leadingCoeff_ne_zero.mpr hp)).trans
    (hd P.natDegree)

end HilbertianFields.FunctionFields
