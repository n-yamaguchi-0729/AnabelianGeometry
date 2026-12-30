/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Algebra.Ring.Pi

/-! # Algebraic closedness of ultrapowers -/

public section

namespace Filter.Germ

open Polynomial

variable {k ι : Type*} [Field k] [IsAlgClosed k]

/-- Lift a monic polynomial to representatives of its coefficients.
A single positive coefficient index controls nonconstancy at almost
every index, allowing a root to be chosen there. -/
theorem isAlgClosed (l : Ultrafilter ι) : IsAlgClosed (Germ l.toFilter k) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  let f : (ι → k) →+* Germ l.toFilter k := coeRingHom _
  have hs : Function.Surjective f := fun a ↦ inductionOn a fun b ↦ ⟨b, rfl⟩
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ hs p
  let n := (q.map f).natDegree
  have hn : 0 < n := hm.natDegree_pos.mpr hp.ne_one
  have he : ∀ᶠ i in l, q.coeff n i = 1 := by
    have h : f (q.coeff n) = 1 := (coeff_map f n).symm.trans hm
    exact coe_eq.mp h
  let π (i : ι) := Pi.evalRingHom (fun _ ↦ k) i
  have hx (i : ι) : ∃ x : k, q.coeff n i = 1 → (q.map (π i)).eval x = 0 := by
    by_cases hi : q.coeff n i = 1
    · have hd : (q.map (π i)).degree ≠ 0 := by
        intro h
        have hz := coeff_eq_zero_of_degree_lt
          (show (q.map (π i)).degree < n from h.trans_lt (WithBot.coe_lt_coe.mpr hn))
        rw [coeff_map] at hz
        exact one_ne_zero (hi.symm.trans hz)
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
      exact ⟨x, fun _ ↦ hx⟩
    exact ⟨0, fun h ↦ (hi h).elim⟩
  choose x hx using hx
  refine ⟨f x, ?_⟩
  rw [eval_map_apply]
  apply coe_eq.mpr
  filter_upwards [he] with i hi
  change π i (q.eval x) = 0
  rw [← eval_map_apply]
  exact hx i hi

end Filter.Germ
