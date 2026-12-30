/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Analysis.Normed.Field.Ultra

/-! # Small polynomial values and nearby conjugates -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open Polynomial IntermediateField

variable {A : Type*} [NontriviallyNormedField A] {b : ℝ} {x : A}

private theorem prod_lower (hb : 0 < b) (s : Multiset A)
    (h : ∀ y ∈ s, b < ‖x - y‖) :
    b ^ s.card ≤ ‖(s.map (fun y ↦ x - y)).prod‖ ∧
      (s ≠ 0 → b ^ s.card < ‖(s.map (fun y ↦ x - y)).prod‖) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero, pow_zero, Multiset.map_zero, Multiset.prod_zero, norm_one]
    exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
  | cons y s ih =>
    have hl := h y (Multiset.mem_cons_self _ _)
    have ht := (ih (fun z hz ↦ h z (Multiset.mem_cons_of_mem hz))).1
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have hu := mul_lt_mul_of_pos_right hl (pow_pos hb s.card) |>.trans_le
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    exact ⟨hu.le, fun _ ↦ hu⟩

/-- A small value of a monic split polynomial locates a nearby root. -/
theorem exists_close_root {P : A[X]} (hm : P.Monic) (hs : P.Splits)
    (hd : 0 < P.natDegree) (hb : 0 < b) (h : ‖P.eval x‖ ≤ b ^ P.natDegree) :
    ∃ y : A, P.eval y = 0 ∧ ‖y - x‖ ≤ b := by
  rw [hs.eval_eq_prod_roots_of_monic hm, hs.natDegree_eq_card_roots] at h
  rw [hs.natDegree_eq_card_roots] at hd
  by_contra! hn
  apply ((prod_lower hb P.roots (x := x) ?_).2 (Multiset.card_pos.mp hd)).not_ge h
  intro y hy
  rw [norm_sub_rev]
  exact hn y ((mem_roots hm.ne_zero).mp hy)

variable {E : Type*} [Field E] [Algebra E A] [Normal E A]

/-- Over a normal extension, the approximating root can be taken in the
orbit of any chosen root of the minimal polynomial. -/
theorem close_conjugate (z : A) (hb : 0 < b)
    (h : ‖aeval x (minpoly E z)‖ ≤ b ^ (minpoly E z).natDegree) :
    ∃ g : Gal(A/E), ‖g z - x‖ ≤ b := by
  have hi := (normal_iff.mp (inferInstance : Normal E A) z).1
  have hm := (minpoly.monic hi).map (algebraMap E A)
  have hd := (minpoly.monic hi).natDegree_map (algebraMap E A)
  rw [← eval_map_algebraMap, ← hd] at h
  obtain ⟨y, hy, ht⟩ := exists_close_root hm (Normal.splits' z)
    (hd.symm ▸ minpoly.natDegree_pos hi) hb h
  rw [eval_map_algebraMap] at hy
  obtain ⟨g, hg⟩ := exists_algHom_of_splits_of_aeval (normal_iff.mp inferInstance) hy
  exact ⟨AlgEquiv.ofBijective g (g.normal_bijective _ _ _), by
    change ‖g z - x‖ ≤ b
    rwa [hg]⟩

end Nyll.NeukirchUchida.Local.Rigidity
