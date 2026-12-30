/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Absolute.QuadraticShifts
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Detecting absolute Galois elements on quadratic extensions -/

public section

universe u v

open IntermediateField

namespace Nyll.NeukirchUchida.Absolute

variable {K : Type u} {A : Type v} [Field K] [Field A] [Algebra K A] [CharZero K]
    [Algebra.EssFiniteType ℚ K] [IsAlgClosure K A]

/-- If, locally at every element, a Galois element commutes with an
open subgroup on all quadratic radicals over that element, it is the
identity. The open subgroup may depend on the element. -/
theorem eq_one_of_quadratic_commutators (g : Gal(A/K))
    (h : ∀ a : A, ∃ t : Set A, t.Finite ∧ ∀ σ : Gal(A/K), σ a = a → σ (g a) = g a →
      (∀ b ∈ t, σ b = b) → ∀ z : A, (∀ τ : Gal(A/K), τ a = a → τ (z ^ 2) = z ^ 2) →
        (g⁻¹ * σ⁻¹ * g * σ) z = z) : g = 1 := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  refine AlgEquiv.ext fun a ↦ ?_
  obtain ⟨t, ht, hcomm⟩ := h a
  let s := insert a (insert (g a) t)
  let E := adjoin K s
  have : Finite s := ((ht.insert (g a)).insert a).to_subtype
  have : FiniteDimensional K E := finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x
  have : Algebra.EssFiniteType ℚ E := Algebra.EssFiniteType.comp ℚ K E
  let x : E := ⟨a, subset_adjoin K s (Set.mem_insert _ _)⟩
  let y : E := ⟨g a, subset_adjoin K s (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  suffices x = y from (congrArg Subtype.val this).symm
  apply eq_of_shift_products_square
  intro d n
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d : A) * a - n) (by decide : 0 < 2)
  have hf (τ : Gal(A/K)) (hτ : τ a = a) : τ (z ^ 2) = z ^ 2 := by
    rw [hz, map_sub, map_mul, map_intCast, map_intCast, hτ]
  have hm : z * g z ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro σ hσ
    have hs (b : A) (hb : b ∈ s) := (mem_fixingSubgroup_iff E σ).mp hσ b (subset_adjoin K s hb)
    have ha : σ a = a := hs _ (Set.mem_insert _ _)
    have hg : σ (g a) = g a := hs _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hc := hcomm σ ha hg (fun b hb ↦
      hs b (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hb))) z hf
    change g.symm (σ.symm (g (σ z))) = z at hc
    have he : g (σ z) = σ (g z) := σ.symm_apply_eq.mp (g.symm_apply_eq.mp hc)
    have hv := hf σ ha
    rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hv
    rw [map_mul, ← he]
    rcases hv with h | h
    · rw [h]
    rw [h, map_neg, neg_mul_neg]
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  change algebraMap E A (((d : E) * x - n) * ((d : E) * y - n)) = (z * g z) * (z * g z)
  simp only [map_mul, map_sub, map_intCast]
  rw [← sq, mul_pow, ← map_pow, hz, map_sub, map_mul, map_intCast, map_intCast]
  rfl

end Nyll.NeukirchUchida.Absolute
