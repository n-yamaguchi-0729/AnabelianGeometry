/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.Cancellation
public import Nyll.NeukirchUchida.Positive.Rank.IndependentAt
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Fixed independent residue coordinates at the polynomial primes -/

public section

namespace Nyll.NeukirchUchida.Positive

open MvPolynomial IsLocalRing Divisors WithZero

variable {ι : Type*} {d : ℕ}

private theorem prime_omits_coordinate {k : Type*} [Field k]
    [NormalizationMonoid (MvPolynomial ι k)] (e : Fin (d + 1) ≃ ι)
    (q : PrimeIndex (MvPolynomial ι k)) :
    ∃ j : Fin (d + 1), ∀ a : MvPolynomial (Fin d) k, a ≠ 0 →
      ¬q.val ∣ rename (e ∘ j.succAbove) a := by
  have hn : q.val.vars.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro h
    have he := vars_eq_empty_iff_eq_C.mp h
    have h₀ : q.val.coeff 0 ≠ 0 := fun hc ↦ q.property.1.ne_zero
      (he.trans (by rw [hc, map_zero]))
    exact q.property.1.not_isUnit
      (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr h₀, he⟩)
  obtain ⟨j, hj⟩ := hn
  obtain ⟨i, rfl⟩ := e.surjective j
  refine ⟨i, fun a ha ↦ ?_⟩
  let f := e ∘ i.succAbove
  have hi : Function.Injective f := e.injective.comp Fin.succAbove_right_injective
  have h₀ := (map_ne_zero_iff (rename f) (rename_injective f hi)).mpr ha
  rintro ⟨b, hb⟩
  have hb₀ : b ≠ 0 := fun h ↦ h₀ (by rw [hb, h, mul_zero])
  have h : e i ∈ (rename (e ∘ i.succAbove) a).vars := by
    rw [hb, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq q.property.1.ne_zero hb₀]
    exact Nat.ne_of_gt (Nat.add_pos_left
      (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hj)) _)
  obtain ⟨m, _, hm⟩ := mem_vars_rename _ _ h
  exact i.succAbove_ne m (e.injective hm)

variable {p : ℕ} [Fact p.Prime] {k₀ : Type*} [Field k₀] [Algebra (ZMod p) k₀]
    [NormalizationMonoid (MvPolynomial ι k₀)] (R : Type*) [Field R]
    [Algebra (MvPolynomial ι k₀) R] [IsFractionRing (MvPolynomial ι k₀) R]
    {A : Type*} [Field A] [Algebra R A]

local notation "P" => MvPolynomial ι k₀

/-- Delete one variable occurring in the prime. Of the original coordinate
tuples, at least one gives independent reductions at every prolongation. -/
theorem prime_coordinates (e : Fin (d + 1) ≃ ι) (q : PrimeIndex P) (U : ValuationSubring A)
    (he : U.comap (algebraMap R A) = (place R q).valuationSubring) :
    ∃ j : Fin (d + 1), IndependentAt p U
      (fun m ↦ algebraMap R A (algebraMap P R (X (e (j.succAbove m))))) := by
  obtain ⟨j, hj⟩ := prime_omits_coordinate e q
  let f := (algebraMap R A).comp (algebraMap P R)
  have hf (a : P) : f a ∈ U := by
    change algebraMap P R a ∈ U.comap (algebraMap R A)
    rw [he, Valuation.mem_valuationSubring_iff]
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le_one
    rw [primeVal_apply R q.property.1 ha, ← exp_zero, exp_le_exp]
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  let k := (residue U).comp (f.codRestrict U hf)
  let _ : Algebra k₀ (ResidueField U) := (k.comp (algebraMap k₀ P)).toAlgebra
  let _ : Algebra (ZMod p) (ResidueField U) :=
    Algebra.compHom (ResidueField U) (algebraMap (ZMod p) k₀)
  have : IsScalarTower (ZMod p) k₀ (ResidueField U) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let k' : P →ₐ[k₀] ResidueField U := { toRingHom := k, commutes' _ := rfl }
  let g := e ∘ j.succAbove
  have hi : Function.Injective g := e.injective.comp Fin.succAbove_right_injective
  refine ⟨j, inferInstance, fun m ↦ f.codRestrict U hf (X (g m)), fun _ ↦ rfl, ?_⟩
  have hmap : k'.comp (rename g) = aeval (fun m ↦ k (X (g m))) := by
    apply MvPolynomial.algHom_ext
    intro m
    rw [aeval_X, AlgHom.comp_apply, rename_X]
    rfl
  change AlgebraicIndependent (ZMod p) (fun m ↦ k (X (g m)))
  apply AlgebraicIndependent.restrictScalars (algebraMap (ZMod p) k₀).injective
  apply algebraicIndependent_iff.mpr
  intro a ha
  by_contra hn
  rw [← hmap] at ha
  let b := rename g a
  have hb : b ≠ 0 := (map_ne_zero_iff _ (rename_injective g hi)).mpr hn
  have hu : place R q (algebraMap P R b) = 1 :=
    (primeVal_unit_iff R q.property.1 hb).mpr (hj a hn)
  have h₁ : (U.comap (algebraMap R A)).valuation (algebraMap P R b) = 1 := by
    rw [he]
    exact ((place R q).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one.mp hu
  exact (residue_ne_zero_iff_isUnit _).mpr ((U.valuation_eq_one_iff (f.codRestrict U hf b)).mpr
    ((U.valuation_comap_isEquiv (algebraMap R A)).eq_one_iff_eq_one.mpr h₁)) ha

end Nyll.NeukirchUchida.Positive
