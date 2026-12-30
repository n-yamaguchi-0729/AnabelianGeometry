/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.SignChanges
public import Nyll.NeukirchUchida.Gonality.Coordinate

/-! # Descent of low-degree functions on multiquadratic covers -/

public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve IntermediateField IsLocalRing Horizontal Module

namespace Radicals

variable {ι k F M A : Type*} [Field k] [Field F] [Field M] [Field A]
    [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]
    [Algebra F A] [Algebra M A] [IsScalarTower F M A] (r : Radicals k F M ι)

omit [Algebra k M] [IsScalarTower k F M] in
private theorem fixed_of_flips [Finite ι] {x : A}
    (hx : ∀ g h : Gal(A/F), (∀ j, g (r.roots A j) = h (r.roots A j)) → g x = h x)
    (hf : ∀ i, ∃ g : Gal(A/F), Flips (r.roots A) i g ∧ g x = x) :
    ∀ g : Gal(A/F), g x = x := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∀ g : Gal(A/F), (∀ i ∉ s, g (r.roots A i) = r.roots A i) →
      g x = x from fun g ↦ this Finset.univ g (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun g hg ↦ hx g 1 fun i ↦ hg i (Finset.notMem_empty i)
  | @insert i s hi ih =>
    intro g hg
    obtain ⟨t, ht, he⟩ := hf i
    rcases r.signs g i with h | h
    · apply ih
      intro j hj
      by_cases e : j = i
      · subst j; exact h
      exact hg j (by rwa [Finset.mem_insert, not_or, and_iff_right e])
    have hm : (g * t) x = x := by
      apply ih
      intro j hj
      rw [AlgEquiv.mul_apply]
      by_cases e : j = i
      · subst j; rw [ht.1, map_neg, h, neg_neg]
      rw [ht.2 j e]
      exact hg j (by rwa [Finset.mem_insert, not_or, and_iff_right e])
    simpa only [AlgEquiv.mul_apply, he] using hm

variable [FiniteDimensional F M] [IsCurveOver k M] [FiniteDimensional k (LSpace (0 : Divisor k M))]

theorem parameter_height (i : ι) : height k (r.parameter i) = finrank F M := by
  rw [parameter, map_sub, ← IsScalarTower.algebraMap_apply, height_translate,
    height_parameter r.trans r.gen]

variable [CharZero k] [CharZero A] [IsAlgClosure F A]

/-- The distinct sign changes all occur in the absolute Galois group. -/
theorem exists_flip (A : Type*) [Field A] [Algebra F A] [Algebra M A] [IsScalarTower F M A]
    [CharZero A] [IsAlgClosure F A] (i : ι) : ∃ g : Gal(A/F), Flips (r.roots A) i g := by
  have hh : 0 < height k (r.parameter i) := by
    rw [r.parameter_height, Nat.cast_pos]; exact finrank_pos
  obtain ⟨w, hw⟩ := exists_zero_of_height_pos (r.parameter_ne i) hh
  obtain ⟨U, hc, he⟩ := prolong_place (A := A) w
  obtain ⟨g, -, hg⟩ := r.inertia_flip he hw
  exact ⟨g.val, hg⟩

/-- A low-degree function determined by the signs of the radicals is fixed
by every sign change and therefore comes from the coefficient field up to
algebraic extension. -/
theorem algebraic_of_small_conjugates [Finite ι] {x : M}
    (hx : ∀ g h : Gal(A/F), (∀ j, g (r.roots A j) = h (r.roots A j)) →
      g (algebraMap M A x) = h (algebraMap M A x))
    (hb : ∀ g : Gal(A/F), ∃ y : M, algebraMap M A y = g (algebraMap M A x) ∧
      8 * height k y < finrank F M) : IsAlgebraic k x := by
  have h₀ : 8 * height k x < finrank F M := by
    obtain ⟨y, he, hy⟩ := hb 1
    exact (algebraMap M A).injective he ▸ hy
  have hfix : ∀ g : Gal(A/F), g (algebraMap M A x) = algebraMap M A x := by
    apply r.fixed_of_flips hx
    intro i
    obtain ⟨g, hg⟩ := r.exists_flip A i
    obtain ⟨y, he, hy⟩ := hb g
    refine ⟨g, hg, he.symm.trans (congrArg _ ?_)⟩
    by_contra hn
    have h := height_le_of_orders k (r.parameter_ne i) (sub_ne_zero.mpr (Ne.symm hn))
      (fun w hw ↦ by
        obtain ⟨U, hc, hu⟩ := prolong_place (A := A) w
        exact r.order_difference hu hw hg hx (sub_ne_zero.mpr (Ne.symm hn)) (by rw [map_sub, he]))
    rw [r.parameter_height] at h
    have := height_sub k x y
    omega
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨b, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  rw [IsScalarTower.algebraMap_apply F M A] at he
  obtain rfl := (algebraMap M A).injective he
  apply (isAlgebraic_algebraMap_iff (algebraMap F M).injective).mpr
  exact algebraic_of_small_height r.gen (M := M) (by omega)

end Radicals

end Nyll.NeukirchUchida.Gonality
