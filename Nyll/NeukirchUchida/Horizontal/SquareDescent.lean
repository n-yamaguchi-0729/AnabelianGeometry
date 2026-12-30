/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaTests
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Descent of square roots obtained by changing constants

A square root in a finite Galois extension transforms by signs. If the
automorphisms fixing the algebraic constants also fix this square root,
a suitable trace after multiplication by a constant is nonzero. The
quotient of the trace by the original root is algebraic over the base.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField

variable (K : Type*) {F A : Type*} [Field K] [Field F] [Field A]
    [Algebra K F] [Algebra F A] [Algebra K A] [IsScalarTower K F A]

private theorem finite_radical_descent [FiniteDimensional F A] [IsGalois F A] [CharZero A]
    {a : F} {y : A} (ha : a ≠ 0) (hy : y ^ 2 = algebraMap F A a)
    (h : ∀ σ : Gal(A/F), (∀ c : algebraicClosure K A, σ c = c) → σ y = y) :
    ∃ b : F, b ≠ 0 ∧ IsAlgebraic K (a / b ^ 2) := by
  classical
  let C := algebraicClosure K A
  have hy₀ : y ≠ 0 := fun he ↦ (map_ne_zero (algebraMap F A)).mpr ha
    (by rw [← hy, he, zero_pow (by decide : 2 ≠ 0)])
  let f (σ : Gal(A/F)) : C →* A := σ.toMonoidHom.comp (algebraMap C A).toMonoidHom
  let w (σ : Gal(A/F)) := σ y / y
  obtain ⟨c, hc⟩ := exists_nonzero_character_sum f w 1 fun σ hσ ↦
    (div_eq_one_iff_eq hy₀).mpr (h σ fun z ↦ DFunLike.congr_fun hσ z)
  let z := ∑ σ : Gal(A/F), σ (y * c.val)
  have hz : z / y = ∑ σ, w σ * f σ c := by
    unfold z
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      change σ (y * c.val) / y = σ y / y * σ c
      rw [map_mul, div_mul_eq_mul_div]
  have hz₀ : z ≠ 0 := fun he ↦ hc (by rw [← hz, he, zero_div])
  have halg : z / y ∈ C := by
    rw [hz]
    apply C.sum_mem
    intro σ _
    have hs : σ y ^ 2 = y ^ 2 := by rw [← map_pow, hy, σ.commutes]
    have hw : w σ ∈ C := by
      unfold w
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
      · rw [he, div_self hy₀]; exact C.one_mem
      rw [he, neg_div, div_self hy₀]; exact C.neg_mem C.one_mem
    apply C.mul_mem hw
    exact mem_algebraicClosure_iff.mpr
      ((isAlgebraic_algHom_iff (σ.restrictScalars K).toAlgHom σ.injective).mpr
        (mem_algebraicClosure_iff.mp c.property))
  have hfix : z ∈ Set.range (algebraMap F A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    unfold z
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ rfl
  obtain ⟨b, hb⟩ := hfix
  refine ⟨b, fun h₀ ↦ hz₀ (by rw [← hb, h₀, map_zero]), ?_⟩
  apply (isAlgebraic_algebraMap_iff (algebraMap F A).injective).mp
  rw [map_div₀, map_pow, hb, ← hy, ← div_pow, ← inv_div]
  rw [sq]
  exact mem_algebraicClosure_iff.mp (C.mul_mem (C.inv_mem halg) (C.inv_mem halg))

/-- If a square root can be obtained by adjoining algebraic constants, its
square class is represented by a constant in the original field. -/
theorem square_descent [CharZero F] [IsGalois F A]
    {a : F} (ha : a ≠ 0) {y : A} (hy : y ^ 2 = algebraMap F A a)
    (hc : y ∈ adjoin F (algebraicClosure K A : Set A)) :
    ∃ b : F, b ≠ 0 ∧ IsAlgebraic K (a / b ^ 2) := by
  obtain ⟨s, hs, hys⟩ := exists_finset_of_mem_adjoin hc
  let E := FiniteGaloisIntermediateField.adjoin F (s : Set A)
  let j : adjoin F (s : Set A) →ₐ[F] E := inclusion
    (adjoin_le_iff.mpr (FiniteGaloisIntermediateField.subset_adjoin F _))
  let z := j ⟨y, hys⟩
  let : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K E A := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K F A, IsScalarTower.algebraMap_apply K F E,
      IsScalarTower.algebraMap_apply F E A]
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hz : z ^ 2 = algebraMap F E a := Subtype.ext hy
  refine finite_radical_descent K ha hz ?_
  intro σ hσ
  have he : σ.toAlgHom.comp j = j := by
    apply adjoin_algHom_ext
    intro x hx
    let v := j ⟨x, subset_adjoin _ _ hx⟩
    have hv : v ∈ algebraicClosure K E := mem_algebraicClosure_iff.mpr
      ((isAlgebraic_algebraMap_iff (algebraMap E A).injective).mp
        (mem_algebraicClosure_iff.mp (hs hx)))
    exact hσ ⟨v, hv⟩
  exact DFunLike.congr_fun he ⟨y, hys⟩

end Nyll.NeukirchUchida.Horizontal
