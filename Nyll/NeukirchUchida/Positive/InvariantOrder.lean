/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ConstantExtension

/-! # Galois-stable orders on an extension of constants -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField WithZero

variable {k K S : Type*} [Field k] [Field K] [Field S]
    [Algebra k K] [Algebra K S] [Algebra k S] [IsScalarTower k K S]

local notation "E" => constantExtension k K S

private theorem stable_constants (g : Gal(S/K)) : ∀ x ∈ E, g x ∈ E := by
  intro x hx
  change x ∈ adjoin K (algebraicClosure k S : Set S) at hx
  induction hx using adjoin_induction with
  | mem x hx =>
    exact subset_adjoin K _
      ((map_mem_algebraicClosure_iff (g.restrictScalars k).toAlgHom).2 hx)
  | algebraMap a => rw [g.commutes]; exact IntermediateField.algebraMap_mem E a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- Restrict an ambient automorphism to the geometric field. -/
theorem restrict_constants (g : Gal(S/K)) :
    ∃ e : Gal(E/K), ∀ x : E, (e x : S) = g x := by
  obtain ⟨e, he⟩ := exists_restriction E g.toRingEquiv (stable_constants g)
    (stable_constants g.symm)
  have hc (x : K) : e (algebraMap K E x) = algebraMap K E x := by
    apply (algebraMap E S).injective
    rw [← he, ← IsScalarTower.algebraMap_apply]
    exact g.commutes x
  exact ⟨AlgEquiv.ofCommutes e hc, fun x ↦ (he x).symm⟩

private theorem maps_const {F : Type*} [Field F] [Algebra k F] (e : Gal(F/k))
    (x : algebraicClosure k F) : e (algebraMap (algebraicClosure k F) F x) ∈
      Set.range (algebraMap (algebraicClosure k F) F) :=
  ⟨e.algebraicClosure x, rfl⟩

/-- Any transcendental ground-field element has nonzero order in the
geometric field for an integral order stabilized by an open subgroup. -/
theorem invariant_order [Algebra.EssFiniteType k K] {x : K} (hx : Transcendental k x) :
    ∃ (v : E →* ℤᵐ⁰) (s : Set S), log (v (algebraMap K E x)) ≠ 0 ∧ s.Finite ∧
      ∀ g : Gal(S/K), (∀ y ∈ s, g y = y) →
        ∃ e : Gal(E/K), (∀ y : E, (e y : S) = g y) ∧ ∀ y, v (e y) = v y := by
  have := finite_type_constantExtension (k := k) (K := K) (S := S)
  have ht : Transcendental k (algebraMap K E x) :=
    (transcendental_algebraMap_iff (algebraMap K E).injective).mpr hx
  obtain ⟨v, t, hv, ht', h⟩ := exists_stable_order ht.algebraicClosure
  refine ⟨v, _, hv, ht'.image (algebraMap E S), fun g hg ↦ ?_⟩
  obtain ⟨e, he⟩ := restrict_constants (k := k) g
  refine ⟨e, he, h e.toRingEquiv ?_ (maps_const (e.restrictScalars k))
    (maps_const (e.symm.restrictScalars k))⟩
  intro y hy
  apply (algebraMap E S).injective
  exact (he y).trans (hg _ ⟨_, hy, rfl⟩)

end Nyll.NeukirchUchida.Positive
