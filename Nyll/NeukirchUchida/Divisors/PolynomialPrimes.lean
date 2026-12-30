/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.RationalPresentation
public import Nyll.NeukirchUchida.Horizontal.GenericFamily
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Variables

/-! # Independent coordinates at the prime divisors of a rational field -/

@[expose] public section

namespace Nyll.NeukirchUchida.Divisors

open MvPolynomial IsLocalRing Horizontal WithZero

variable {d : ℕ}

local notation "P" => MvPolynomial (Fin (d + 1)) ℚ

variable [norm : NormalizationMonoid (MvPolynomial (Fin (d + 1)) ℚ)]

private theorem prime_variable (p : PrimeIndex P) : ∃ j, j ∈ p.val.vars := by
  apply Finset.ne_empty_iff_nonempty.mp
  intro h
  have he := vars_eq_empty_iff_eq_C.mp h
  have hn : p.val.coeff 0 ≠ 0 := fun h₀ ↦ p.property.1.ne_zero
    (he.trans (by rw [h₀, map_zero]))
  exact p.property.1.not_isUnit
    (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hn, he⟩)

private theorem prime_not_dvd (p : PrimeIndex P) {j : Fin (d + 1)} (hj : j ∈ p.val.vars)
    {q : MvPolynomial (Fin d) ℚ} (hq : q ≠ 0) : ¬p.val ∣ rename j.succAbove q := by
  have hn := (map_ne_zero_iff (rename j.succAbove)
    (rename_injective j.succAbove Fin.succAbove_right_injective)).mpr hq
  rintro ⟨b, hb⟩
  have hb₀ : b ≠ 0 := fun e ↦ hn (by rw [hb, e, mul_zero])
  have h : j ∈ (rename j.succAbove q).vars := by
    rw [hb, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq p.property.1.ne_zero hb₀]
    exact Nat.ne_of_gt (Nat.add_pos_left
      (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hj)) _)
  obtain ⟨i, _, hi⟩ := mem_vars_rename _ _ h
  exact j.succAbove_ne i hi

variable (R : Type*) [Field R]
    [Algebra (MvPolynomial (Fin (d + 1)) ℚ) R]
    [IsFractionRing (MvPolynomial (Fin (d + 1)) ℚ) R]
    {A : Type*} [Field A] [Algebra R A]

/-- Delete one variable appearing in the defining equation of the prime.
The other variables are independent in the residue of any prolongation. -/
theorem prime_coordinates (p : PrimeIndex P) (U : ValuationSubring A)
    (he : U.comap (algebraMap R A) = (place R p).valuationSubring) :
    ∃ j : Fin (d + 1), IndependentAt U
      (fun i ↦ algebraMap R A (algebraMap P R (X (j.succAbove i)))) := by
  obtain ⟨j, hj⟩ := prime_variable p
  let f := (algebraMap R A).comp (algebraMap P R)
  have hf (a : P) : f a ∈ U := by
    change algebraMap P R a ∈ U.comap (algebraMap R A)
    rw [he, Valuation.mem_valuationSubring_iff]
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le_one
    rw [primeVal_apply R p.property.1 ha, ← exp_zero, exp_le_exp]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  let k := (residue U).comp (f.codRestrict U hf)
  have : CharZero (ResidueField U) := charZero_of_injective_ringHom (k.comp C).injective
  refine ⟨j, inferInstance, fun i ↦ f.codRestrict U hf (X (j.succAbove i)), fun _ ↦ rfl, ?_⟩
  let e := k.toRatAlgHom.comp (rename j.succAbove)
  have hmap : e = aeval (fun i ↦ k (X (j.succAbove i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, AlgHom.comp_apply, rename_X]
    rfl
  change AlgebraicIndependent ℚ (fun i ↦ k (X (j.succAbove i)))
  apply algebraicIndependent_iff.mpr
  intro q hq
  by_contra hn
  rw [← hmap] at hq
  let a := rename j.succAbove q
  have ha : a ≠ 0 := (map_ne_zero_iff _
    (rename_injective j.succAbove Fin.succAbove_right_injective)).mpr hn
  have hu : place R p (algebraMap P R a) = 1 :=
    (primeVal_unit_iff R p.property.1 ha).mpr (prime_not_dvd p hj hn)
  have h₁ : (U.comap (algebraMap R A)).valuation (algebraMap P R a) = 1 := by
    rw [he]
    exact ((place R p).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one.mp hu
  exact (residue_ne_zero_iff_isUnit _).mpr ((U.valuation_eq_one_iff (f.codRestrict U hf a)).mpr
    ((U.valuation_comap_isEquiv (algebraMap R A)).eq_one_iff_eq_one.mpr h₁)) hq

end Nyll.NeukirchUchida.Divisors
