/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.CoefficientNorm
public import Nyll.NeukirchUchida.Transcendental

/-! # Orders invariant under a finite set of constraints -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField WithZero Module

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- Restrict a field automorphism preserving an intermediate field in
both directions. The action on its coefficient field may be nontrivial. -/
theorem exists_restriction (C : IntermediateField k E) (σ : E ≃+* E)
    (h : ∀ x ∈ C, σ x ∈ C) (h' : ∀ x ∈ C, σ.symm x ∈ C) :
    ∃ e : C ≃+* C, ∀ x : C, σ (algebraMap C E x) = algebraMap C E (e x) := by
  let e : C ≃+* C :=
    { toFun x := ⟨σ x, h x x.property⟩
      invFun x := ⟨σ.symm x, h' x x.property⟩
      left_inv x := Subtype.ext (σ.symm_apply_apply x)
      right_inv x := Subtype.ext (σ.apply_symm_apply x)
      map_mul' x y := Subtype.ext (map_mul σ (x : E) (y : E))
      map_add' x y := Subtype.ext (map_add σ (x : E) (y : E)) }
  exact ⟨e, fun _ ↦ rfl⟩

private theorem adjoin_stable (s : Set E) (σ : E ≃+* E)
    (hs : ∀ x ∈ s, σ x = x)
    (hk : ∀ y : k, σ (algebraMap k E y) ∈ Set.range (algebraMap k E)) :
    ∀ x ∈ adjoin k s, σ x ∈ adjoin k s := by
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx => rw [hs x hx]; exact subset_adjoin _ _ hx
  | algebraMap c =>
    obtain ⟨y, hy⟩ := hk c
    rw [← hy]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- A transcendental element admits a nonzero integral order invariant
under all automorphisms preserving the constants and fixing finitely
many prescribed elements. -/
theorem exists_stable_order [Algebra.EssFiniteType k E] {x : E} (hx : Transcendental k x) :
    ∃ (v : E →* ℤᵐ⁰) (s : Set E), log (v x) ≠ 0 ∧ s.Finite ∧
      ∀ σ : E ≃+* E, (∀ a ∈ s, σ a = a) →
        (∀ y : k, σ (algebraMap k E y) ∈ Set.range (algebraMap k E)) →
        (∀ y : k, σ.symm (algebraMap k E y) ∈ Set.range (algebraMap k E)) →
        ∀ y, v (σ y) = v y := by
  classical
  obtain ⟨C, hC, -, alg, tower, fin, hX⟩ := exists_curve_parameter hx
  obtain ⟨t, ht, ht'⟩ := fg_def.mp (essFiniteType_iff.mp hC)
  let v := RatFunc.inftyValuation C
  refine ⟨v.toMonoidWithZeroHom.toMonoidHom.comp (Algebra.norm (RatFunc C)), insert x t, ?_,
    ht.insert x, ?_⟩
  · change log (v (Algebra.norm (RatFunc C) x)) ≠ 0
    rw [← hX, Algebra.norm_algebraMap, map_pow, log_pow, RatFunc.inftyValuation.X,
      log_exp, nsmul_eq_mul, mul_one]
    exact Int.natCast_ne_zero.mpr finrank_pos.ne'
  intro σ hs hk hk' y
  have hf (a : E) (ha : a ∈ t) := hs a (Set.mem_insert_of_mem x ha)
  have hf' (a : E) (ha : a ∈ t) : σ.symm a = a := σ.symm_apply_eq.mpr (hf a ha).symm
  obtain ⟨e, he⟩ := exists_restriction C σ (ht' ▸ adjoin_stable t σ hf hk)
    (ht' ▸ adjoin_stable t σ.symm hf' hk')
  exact norm_order_invariant e σ he (by rw [hX]; exact hs x (Set.mem_insert x t)) y

end Nyll.NeukirchUchida.Positive
