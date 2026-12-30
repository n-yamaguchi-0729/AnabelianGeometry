/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProjectiveFactors
public import Nyll.GaloisCohomology.FieldTheory.DisjointOrbit

/-! # Recovering nonconstant factors from products in two disjoint fields -/

public section

namespace AlgebraicCurve

open IntermediateField GaloisCohomology

variable {k X ι : Type*} [Field k] [Field X] [Algebra k X]
    (A C : IntermediateField k X) [IsAlgClosed C]

private theorem constant_of_algebraic {y : X} (h : IsAlgebraic C y) : y ∈ C := by
  have hm := mem_algebraicClosure_iff.mpr h
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C X)] at hm
  obtain ⟨a, he⟩ := mem_bot.mp hm
  rw [← he]
  exact a.property

/-- If a nonzero power of a value splits into one factor in each
field, the conjugate value differs by a scalar. Zero is allowed. -/
theorem scalar_of_mixed_power (g : RingAut X) (hg : ∀ a ∈ A, g a = a)
    (hc : ∀ z, g z ∈ C ↔ z ∈ C) {y : X}
    (h : ∃ d : ℕ, d ≠ 0 ∧ ∃ (a : A) (c : C), y ^ d = (a : X) * (c : X)) :
    ∃ u : C, g y = u • y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [hy, map_zero, smul_zero]⟩
  obtain ⟨d, hd, a, c, he⟩ := h
  have ha : (a : X) ≠ 0 := left_ne_zero_of_mul (he ▸ pow_ne_zero d hy)
  have hm : (g y / y) ^ d ∈ C := by
    rw [div_pow, ← map_pow, he, map_mul, hg _ a.property, mul_div_mul_left _ _ ha]
    exact C.div_mem ((hc _).mpr c.property) c.property
  have hu : g y / y ∈ C := constant_of_algebraic C (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hd)
    (isAlgebraic_algebraMap (A := X) (⟨_, hm⟩ : C)))
  exact ⟨⟨_, hu⟩, by rw [Algebra.smul_def]; exact (div_mul_cancel₀ _ hy).symm⟩

variable [IsAlgClosed A] [IsAlgClosed X] [Infinite k]

/-- If at more than twice the number of factors a positive power
of the translated product is a simple product of an element from
each field, every factor outside the second belongs to the first.
The power and both multipliers may vary arbitrarily with the node. -/
theorem mem_of_mixed_products (hd : A.LinearDisjoint C) (s : Finset ι) (z : ι → X)
    (t : Finset k) (ht : 2 * s.card < t.card)
    (h : ∀ x ∈ t, ∃ d : ℕ, d ≠ 0 ∧ ∃ (a : A) (c : C),
      (∏ i ∈ s, (z i - algebraMap k X x)) ^ d = (a : X) * (c : X))
    {i : ι} (hi : i ∈ s) (hz : z i ∉ C) : z i ∈ A := by
  apply mem_of_finite_orbit A C hd
  apply (s.finite_toSet.image z).subset
  rintro _ ⟨g, hg, hc, rfl⟩
  let j : k ↪ C := ⟨algebraMap k C, (algebraMap k C).injective⟩
  have hn : Transcendental C (g (z i)) := fun ha ↦ hz ((hc _).mp (constant_of_algebraic C ha))
  have hr (b : C) (hb : b ∈ t.map j) :
      ∃ u : C, (∏ i ∈ s, (g (z i) - algebraMap C X b)) =
        u • (∏ i ∈ s, (z i - algebraMap C X b)) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hb
    have hk : g (algebraMap k X x) = algebraMap k X x := hg _ (A.algebraMap_mem x)
    obtain ⟨u, hu⟩ := scalar_of_mixed_power A C g hg hc (h x hx)
    rw [map_prod] at hu
    simp_rw [map_sub, hk] at hu
    exact ⟨u, hu⟩
  obtain ⟨a, ha, he⟩ := factor_of_projective_values s z (fun i ↦ g (z i)) (t.map j)
    (by rwa [Finset.card_map]) hr hi hn
  exact ⟨a, ha, he.symm⟩

end AlgebraicCurve
