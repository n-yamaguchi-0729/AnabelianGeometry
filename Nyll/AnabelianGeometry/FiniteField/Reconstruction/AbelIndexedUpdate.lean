/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndexedCondition

/-! # Choosing a single coordinate last in a finite set of places -/

public section

namespace AlgebraicCurve.Constructible

open Filter

universe u

variable {S : Type*} [DecidableEq S]

private theorem tail_swap_update {X : Type*} {n : ℕ} (e : S ≃ Fin n) (a : S)
    (u : Fin (n + 1) → X) :
    Fin.tail (u ∘ Equiv.swap 0 (e a).succ) ∘ e = Function.update (Fin.tail u ∘ e) a (u 0) := by
  funext b
  change u (Equiv.swap 0 (e a).succ (e b).succ) = _
  by_cases hb : b = a
  · subst b
    rw [Equiv.swap_apply_right, Function.update_self]
  · have hne : (e b).succ ≠ (e a).succ := (Fin.succ_injective _).ne (e.injective.ne hb)
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne, Function.update_of_ne hb]
    rfl

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F] [Fintype S]
  {p : (S → Place K F) → Prop}

/-- A constructible condition holds on general tuples if and only if it holds
after an independent general replacement of any one coordinate. -/
theorem IndexedCondition.eventually_update_iff (h : IndexedCondition p)
    (R : Place K F) (a : S) :
    (∀ᶠ t in indexedCofinite S, ∀ᶠ P in cofinite, p (Function.update t a P)) ↔
      ∀ᶠ t in indexedCofinite S, p t := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places R
  let e := Fintype.equivFin S
  let q (t : Fin (Fintype.card S + 1) → Place K F) := p (Fin.tail t ∘ e)
  have hq : IndexedCondition q := by
    intro I A _ _ x t ht
    exact h (fun i => Fin.tail (t i) ∘ e) (fun b => ht (e b).succ)
  let c := placeParameter R
  have hswap := c.swapTupleWith c c.exchanges_self
    (p := fun P t => p (Function.update (t ∘ e) a P))
    (fun P t hp ht => h.update a (t := fun i => t i ∘ e) (fun j => ht (e j)) hp)
  have htail := eventually_tuple_swap_iff R 0 (e a).succ hq
  rw [eventually_tuple_succ, eventually_tuple_succ] at htail
  simp only [q, tail_swap_update, Fin.tail_cons, Fin.cons_zero, eventually_const] at htail
  rw [eventually_indexed_iff, eventually_indexed_iff]
  exact hswap.symm.trans htail

end AlgebraicCurve.Constructible
