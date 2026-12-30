/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Sums of a correspondence on two Abel curves

A finite correspondence has finite fibers after taking point sums at
each class with finitely many expressions as a sum. Translates by the
graph of the group map turn a single such fiber into a uniform bound on
the differences of all additional pairs.
-/

@[expose] public section

namespace AnabelianGeometry.FiniteField

variable {X Y A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Joint image of the two point sums, with every summand required
to be a pair of the given correspondence. -/
def correspondenceSum (a : X → A) (b : Y → B) (R : X → Y → Prop) (n : ℕ)
    (x : A) (y : B) : Prop :=
  ∃ (u : Fin n → X) (v : Fin n → Y),
    (∀ i, R (u i) (v i)) ∧ ∑ i, a (u i) = x ∧ ∑ i, b (v i) = y

variable {a : X → A} {b : Y → B} {R : X → Y → Prop} {n : ℕ}

/-- At a class with finite fiber for the first sum the joint image
has finite fiber as well. -/
theorem finite_correspondenceSum_fiber (b : Y → B)
    (hR : ∀ p, {q | R p q}.Finite) {x : A}
    (hx : {u : Fin n → X | ∑ i, a (u i) = x}.Finite) :
    {y | correspondenceSum a b R n x y}.Finite := by
  have ht (u : Fin n → X) : {v : Fin n → Y | ∀ i, R (u i) (v i)}.Finite :=
    Set.Finite.pi' (t := fun i => {q | R (u i) q}) (fun i => hR _)
  have h := hx.biUnion fun u _ => (ht u).image (fun v => ∑ i, b (v i))
  refine h.subset ?_
  rintro y ⟨u, v, h, hu, hv⟩
  exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, v, h, hv⟩⟩

/-- A correspondence containing the graph of an Abel map over a group
homomorphism contains its entire group graph after taking enough sums. -/
theorem correspondenceSum_graph (φ : A →+ B) (e : X → Y)
    (he : ∀ p, b (e p) = φ (a p)) (hr : ∀ p, R p (e p))
    (hs : ∀ x, ∃ u : Fin n → X, ∑ i, a (u i) = x) (x : A) :
    correspondenceSum a b R n x (φ x) := by
  obtain ⟨u, hu⟩ := hs x
  refine ⟨u, fun i => e (u i), fun i => hr _, hu, ?_⟩
  rw [← hu, map_sum]
  exact Finset.sum_congr rfl fun i _ => he _

/-- Translating a pair to a single fiber of a sum correspondence shows
that only finitely many errors in the second coordinate can occur. -/
theorem finite_discrepancies_of_translated_sums (φ : A →+ B)
    (hR : ∀ p, {q | R p q}.Finite) {x : A}
    (hx : {u : Fin n → X | ∑ i, a (u i) = x}.Finite)
    {S : X → Y → Prop}
    (hs : ∀ z p q, S p q → correspondenceSum a b R n (z + a p) (φ z + b q)) :
    {d | ∃ p q, S p q ∧ b q - φ (a p) = d}.Finite := by
  refine ((finite_correspondenceSum_fiber b hR hx).image (fun y => y - φ x)).subset ?_
  rintro d ⟨p, q, hpq, rfl⟩
  have h := hs (x - a p) p q hpq
  rw [sub_add_cancel, map_sub] at h
  refine ⟨_, h, ?_⟩
  change φ x - φ (a p) + b q - φ x = b q - φ (a p)
  rw [sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]

end AnabelianGeometry.FiniteField
