/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.NormProduct
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Ring.Aut

/-! # Simultaneous specialization coordinates for inseparable norms -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

universe u v w

/-- The norm of a purely inseparable element, viewed upstairs, is the element
raised to the degree. A Frobenius power reduces to a scalar norm. -/
theorem norm_of_pure_extension (R : Type*) {K : Type*} [Field R] [Field K] [Algebra R K]
    [FiniteDimensional R K] [IsPurelyInseparable R K] (x : K) :
    algebraMap R K (Algebra.norm R x) = x ^ finrank R K := by
  let p := ringExpChar R
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap R K).injective p
  obtain ⟨m, a, ha⟩ := IsPurelyInseparable.pow_mem R p x
  apply iterateFrobenius_inj K p m
  rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow,
    pow_right_comm x, ← ha, Algebra.norm_algebraMap, map_pow]

variable (R : Type u) (K : Type v) (A : Type w) [Field R] [Field K] [Field A]
    [Algebra R K] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    [FiniteDimensional R K] [IsAlgClosure R A]

/-- Realize the norm in one finite extension as a product over exactly the
field degree many embeddings counted with multiplicity. The ambient changes
of coordinates fix the base, and one of them is the identity. -/
theorem exists_norm_conjugates :
    ∃ (E : IntermediateField R A) (_ : FiniteDimensional R E)
      (I : Type (max v w)) (_ : Fintype I) (o : I)
      (g : I → RingAut A) (σ : I → K →ₐ[R] E),
      Fintype.card I = finrank R K ∧ g o = 1 ∧
      (∀ i c, g i (algebraMap R A c) = algebraMap R A c) ∧
      (∀ i x, algebraMap E A (σ i x) = g i (algebraMap K A x)) ∧
      ∀ x : K, algebraMap R E (Algebra.norm R x) = ∏ i, σ i x := by
  classical
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed R
  let S := separableClosure R K
  let J := S →ₐ[R] A
  let j₀ : J := IsScalarTower.toAlgHom R S A
  have ext (i : J) : ∃ g : Gal(A/R), (∀ x, i x = g (algebraMap S A x)) ∧
      (i = j₀ → g = 1) := by
    by_cases hi : i = j₀
    · subst i
      exact ⟨1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let g := AlgEquiv.ofBijective (i.liftNormal A) (AlgHom.normal_bijective R A A _)
    exact ⟨g, fun x ↦ (i.liftNormal_commutes A x).symm, fun h ↦ (hi h).elim⟩
  choose g hg ho using ext
  let E := normalClosure R K A
  let f (i : J) := (g i).toAlgHom.comp (IsScalarTower.toAlgHom R K A)
  let σ (i : J) : K →ₐ[R] E :=
    (f i).codRestrict E.toSubalgebra fun x ↦ (f i).fieldRange_le_normalClosure ⟨x, rfl⟩
  let I := J × Fin (finrank S K)
  let o : I := (j₀, ⟨0, finrank_pos⟩)
  refine ⟨E, inferInstance, I, inferInstance, o, fun i ↦ (g i.1).toRingEquiv,
    fun i ↦ σ i.1, ?_, ?_, fun i c ↦ (g i.1).commutes c, fun _ _ ↦ rfl, fun x ↦ ?_⟩
  · change Fintype.card ((S →ₐ[R] A) × Fin (finrank S K)) = _
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Field.finSepDegree_eq_of_isAlgClosed, Field.finSepDegree_eq_finrank_of_isSeparable,
      Module.finrank_mul_finrank]
  · exact congrArg AlgEquiv.toRingEquiv (ho j₀ rfl)
  apply (algebraMap E A).injective
  rw [← IsScalarTower.algebraMap_apply R E A, ← Algebra.norm_norm (S := S),
    Algebra.norm_eq_prod_embeddings R A, map_prod, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  change i (Algebra.norm S x) = ∏ _ : Fin (finrank S K), g i (algebraMap K A x)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg,
    IsScalarTower.algebraMap_apply S K A, norm_of_pure_extension S x, map_pow, map_pow]

end Nyll.NeukirchUchida.Positive
