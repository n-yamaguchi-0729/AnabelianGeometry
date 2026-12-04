/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FiniteType

/-! # Finite arithmetic coefficient rings with the prescribed fraction field -/

@[expose] public section

open scoped NumberField

namespace NumberField

/-- Adjoining the integers of the number field to finitely many arithmetic
coefficients preserves finite generation and recovers the whole field as
the fraction field. -/
theorem exists_fg_superalgebra_isFractionRing
    (K : Type*) [Field K] [NumberField K] (T : Subalgebra ℤ K) (hT : T.FG) :
    ∃ S : Subalgebra ℤ K, T ≤ S ∧ S.FG ∧ IsFractionRing S K := by
  let I := integralClosure ℤ K
  let S := T ⊔ I
  have hI : I.FG := I.fg_iff_finiteType.mpr
    (inferInstanceAs (Algebra.FiniteType ℤ (𝓞 K)))
  refine ⟨S, le_sup_left, hT.sup hI, ?_⟩
  let : FaithfulSMul S K := (faithfulSMul_iff_algebraMap_injective S K).mpr Subtype.coe_injective
  apply IsFractionRing.of_field
  intro z
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) z
  have hIle : I ≤ S := le_sup_right
  let f : I →ₐ[ℤ] S := Subalgebra.inclusion hIle
  refine ⟨f a, f (d : 𝓞 K), ?_⟩
  have hd : algebraMap (𝓞 K) K (d : 𝓞 K) ≠ 0 :=
    (IsFractionRing.injective (𝓞 K) K).ne (nonZeroDivisors.ne_zero d.property)
  exact (eq_div_iff hd).mpr h

end NumberField
