/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectFermatQuotients
public import Nyll.NeukirchUchida.Positive.NormalGeometricLevels

/-! # Finite geometric tests detect algebraic quotients of conjugates -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    [Algebra k A] [IsScalarTower k K A] (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "G" => IntermediateField.fixingSubgroup (constantExtension k K A)

include l in
/-- Three geometric point stabilizers suffice to test all the arithmetic
conjugate quotients of one coordinate. The field map may be chosen anew for
each test, and the inclusion of stabilizers need only be one-sided. -/
theorem exists_finite_geometric_quotient_test (x : B) :
    ∃ s : Finset B, ∀ e : B →+* A,
      (∀ b ∈ s, ∀ t ∈ G, φ t b = b → t (e b) = e b) →
      ∀ g : Gal(A/K), φ g x = x → IsAlgebraic k (g (e x) / e x) := by
  classical
  have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
  obtain h₀ | ⟨p, hp, hc⟩ := CharP.exists' k
  · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact False.elim (not_finite k)
  let Q := p ^ 2 + 1
  have hQ : 0 < Q := Nat.succ_pos _
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x hQ
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (1 - x) hQ
  obtain ⟨D, hf, hn, ht⟩ := exists_normal_geometric_level k φ {u, v}
  let E := constantExtension k D A
  have : IsScalarTower K E A := constantExtension_tower k D
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k D A := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K D, ← IsScalarTower.algebraMap_apply K D A,
      ← IsScalarTower.algebraMap_apply k K A]
  have : IsScalarTower k E A := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k D E, ← IsScalarTower.algebraMap_apply D E A,
      ← IsScalarTower.algebraMap_apply k D A]
  have : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    apply (algebraMap E A).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply K E A,
      ← IsScalarTower.algebraMap_apply]
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have := finite_type_constantExtension (k := k) (K := D) (S := A)
  have : CharP E p := charP_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_bot K E A
  have : IsAlgClosure E A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) E⟩
  obtain ⟨M, hM⟩ := Fermat.perfect_conjugate_bound (F := K) (E := E) (A := A) k p
  let n := M * p + 1
  have hmn : M < n := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hp.out.pos)
  have hpn : p.Coprime n := by
    rw [show n = M * p + 1 from rfl, add_comm, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _
  have hnp : 0 < n := Nat.succ_pos _
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq u hnp
  refine ⟨{u, v, a}, fun e he g hg ↦ ?_⟩
  have hu' (t : Gal(A/E)) := (ht t).2 u (by simp only [Finset.mem_insert, true_or])
  have hv' (t : Gal(A/E)) := (ht t).2 v
    (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have h₁ : e u ∈ perfectClosure E A := (mem_perfection_iff_fixed _).mpr fun t ↦
    he u (by simp only [Finset.mem_insert, true_or]) _ (ht t).1 (hu' t)
  have h₂ : e v ∈ perfectClosure E A := (mem_perfection_iff_fixed _).mpr fun t ↦
    he v (by simp only [Finset.mem_insert, true_or, or_true]) _ (ht t).1 (hv' t)
  obtain ⟨σ, hσ⟩ := restrict_normal_geometric k D g
  rw [← hu, map_pow, map_pow, ← div_pow]
  apply IsAlgebraic.pow
  refine hM _ h₁ _ h₂ ?_ g σ hσ n hpn hmn (g (e a) / e a) ?_ ?_
  · rw [← map_pow, ← map_pow, hu, hv, ← map_add, add_sub_cancel, map_one]
  · rw [mem_perfection_iff_fixed]
    intro t
    have h₃ := he a (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
    apply ratio_fixed_of_geometric_stabilizer k l φ (Nat.mul_pos hnp hQ) h₃ g _ (ht t).1
    · rw [pow_mul, ha, hu, hg]
    · rw [pow_mul, ha, map_pow, hu' t]
    rw [pow_mul, ← map_pow, ha, map_pow]
    exact congrArg (fun z ↦ z ^ Q) ((mem_perfection_iff_fixed _).mp h₁ t)
  rw [div_pow, ← map_pow, ← map_pow, ha]

end Nyll.NeukirchUchida.Positive
