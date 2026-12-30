/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.NormClassProduct

/-! # Multiplication of prescribed coordinate values modulo powers -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing KummerMap
open scoped Horizontal

variable (R : Type*) {M E A : Type*} [Field R] [Field M] [Field E] [Field A]
    [Algebra R M] [Algebra R E] [Algebra E A] {I : Type*} [Fintype I]
    (σ : I → M →+* E) (hσ : ∀ x : M, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x)
    (U : ValuationSubring A) {n : ℕ} [NeZero n]

local notation "V" => U.comap (algebraMap E A)
local notation "P" => perfectClosure (ResidueField V) (ResidueField U)

include hσ in
/-- Different coordinates can have distinct target residues, depending on
the coefficient level. Each coordinate is compared to its own local unit
representative before multiplying. -/
theorem weighted_residue_product {q : Classes n M} (Z : I → ResidueField U)
    (h : ∀ i, ∃ y : Mˣ, q = classOf n y ∧
      ∃ a : U, (a : A) = algebraMap E A (σ i y) ∧ IsUnit a ∧
        ∃ z : ResidueField U, z ∈ P ∧ z ^ n = Z i / residue U a)
    {r : Rˣ} (hr : Horizontal.classNorm R n q = classOf n r)
    {b : U} (hb : (b : A) = algebraMap E A (algebraMap R E r)) (hu : IsUnit b) :
    ∃ z : ResidueField U, z ∈ P ∧ z ^ n = (∏ i, Z i) / residue U b := by
  choose y hy a ha ha' z hz hz' using h
  obtain ⟨t, ht, ht'⟩ := residue_norm_conjugates R σ hσ U hy hr ha hb hu
  refine ⟨(∏ i, z i) * t, (P).mul_mem (prod_mem fun i _ ↦ hz i) ht, ?_⟩
  rw [mul_pow, ← Finset.prod_pow, ht']
  simp_rw [hz', Finset.prod_div_distrib]
  have hne : (∏ i, residue U (a i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun i _ ↦ (residue_ne_zero_iff_isUnit _).mpr (ha' i)
  rw [← mul_div_assoc, div_mul_cancel₀ _ hne]

end Nyll.NeukirchUchida.Positive
