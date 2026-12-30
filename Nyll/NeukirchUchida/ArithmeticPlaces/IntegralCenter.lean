/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The prime ideal below a nonarchimedean embedding

The strict unit ball pulls back to a prime ideal of the ring of integers.
Conversely this ideal detects the entire strict unit ball in an algebraic
extension of the rationals, by the valuation ring property in finite layers.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField IsDedekindDomain

variable {A B : Type*} [Field A] [NormedField B] [IsUltrametricDist B]

private lemma norm_integral_le_one (x : B) (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  let V : ValuationSubring B := {
    carrier := {x | ‖x‖ ≤ 1}
    add_mem' := fun {x y} hx hy ↦
      (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    mul_mem' := by
      intro x y hx hy
      change ‖x * y‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
    zero_mem' := by change ‖(0 : B)‖ ≤ 1; simp only [norm_zero, zero_le_one]
    one_mem' := by change ‖(1 : B)‖ ≤ 1; simp only [norm_one, Std.le_refl]
    neg_mem' := fun {x} hx ↦ (norm_neg x).le.trans hx
    mem_or_inv_mem' := by
      intro x
      change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral V x from h.tower_top)
  exact y.property

variable (j : A →+* B)

theorem norm_embedding_le_one (x : 𝓞 A) : ‖j x‖ ≤ 1 :=
  norm_integral_le_one _ (map_isIntegral_int j x.property)

/-- The centre on the algebraic integers of a nonarchimedean embedding. -/
def integralCenter : Ideal (𝓞 A) where
  carrier := {x | ‖j x‖ < 1}
  add_mem' := fun {x y} hx hy ↦ by
    change ‖j ((x : A) + y)‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := by change ‖j 0‖ < 1; simp only [map_zero, norm_zero, zero_lt_one]
  smul_mem' := by
    intro x y hy
    change ‖j ((x : A) * y)‖ < 1
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_embedding_le_one _ _)).trans_lt hy

@[simp] theorem mem_integralCenter (x : 𝓞 A) :
    x ∈ integralCenter j ↔ ‖j x‖ < 1 := Iff.rfl

instance integralCenter_isPrime : (integralCenter j).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    change ¬ ‖j 1‖ < 1
    simp only [map_one, norm_one, lt_self_iff_false, not_false_eq_true]
  intro x y h
  change ‖j ((x : A) * y)‖ < 1 at h
  rw [map_mul, norm_mul] at h
  rw [mem_integralCenter, mem_integralCenter]
  by_contra! hn
  exact h.not_ge (one_le_mul_of_one_le_of_one_le hn.1 hn.2)

theorem norm_embedding_eq_one {x : 𝓞 A} (hx : x ∉ integralCenter j) : ‖j x‖ = 1 :=
  le_antisymm (norm_embedding_le_one _ _) (not_lt.mp hx)

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem denominator_or_inverse {P : Ideal (𝓞 A)} [P.IsPrime] (hp : P ≠ ⊥)
    (x : A) : ∃ n d : 𝓞 A, d ∉ P ∧ (x * d = n ∨ x * n = d) := by
  let E := IntermediateField.adjoin ℚ ({x} : Set A)
  have : NumberField E := {
    to_finiteDimensional := IntermediateField.finiteDimensional_adjoin <|
      fun y _ ↦ Algebra.IsIntegral.isIntegral y }
  let y : E := ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  let v : HeightOneSpectrum (𝓞 E) := ⟨P.under (𝓞 E), Ideal.IsPrime.under _ _,
    Ideal.under_ne_bot _ hp⟩
  obtain ⟨n, d, he⟩ := v.exists_primeCompl_mul_eq_or_mul_eq y
  let f := algebraMap (𝓞 E) (𝓞 A)
  refine ⟨f n, f d, d.property, ?_⟩
  exact he.imp (congrArg (algebraMap E A)) (congrArg (algebraMap E A))

/-- The prime on the algebraic integers detects the entire strict unit ball. -/
theorem norm_lt_one_iff_integral_fraction (hp : integralCenter j ≠ ⊥) (x : A) :
    ‖j x‖ < 1 ↔ ∃ n d : 𝓞 A, n ∈ integralCenter j ∧ d ∉ integralCenter j ∧ x * d = n := by
  constructor
  · intro hx
    obtain ⟨n, d, hd, h | h⟩ := denominator_or_inverse hp x
    · refine ⟨n, d, ?_, hd, h⟩
      rw [mem_integralCenter, ← h, map_mul, norm_mul, norm_embedding_eq_one _ hd, mul_one]
      exact hx
    have he := norm_embedding_eq_one _ hd
    rw [← h, map_mul, norm_mul] at he
    exact (hx.not_ge (he.symm.le.trans <|
      mul_le_of_le_one_right (norm_nonneg _) (norm_embedding_le_one _ _))).elim
  rintro ⟨n, d, hn, hd, he⟩
  rw [mem_integralCenter, ← he, map_mul, norm_mul, norm_embedding_eq_one _ hd, mul_one] at hn
  exact hn

end Nyll.NeukirchUchida.ArithmeticPlaces
