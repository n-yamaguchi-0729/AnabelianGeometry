/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.RootNorm
public import Nyll.NeukirchUchida.Local.Rigidity.Orthogonal
public import Nyll.NeukirchUchida.Local.Rigidity.Conjugates

/-! # A test root and the precision of its conjugates -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IsUltrametricDist

variable {A : Type*} [NontriviallyNormedField A] [IsUltrametricDist A]

open Polynomial IntermediateField

variable {E : Type*} [Field E] [Algebra E A] {z : A} {q : ℕ}

variable {p : ℕ}

/-- A uniformizer measured in the ambient norm, which need not be the
normalized absolute value of the smaller field. -/
structure Parameter (E A : Type*) [Field E] [NontriviallyNormedField A] [Algebra E A]
    (π : E) : Prop where
  /-- The parameter is nonzero. -/
  pos : 0 < ‖algebraMap E A π‖
  /-- The parameter belongs to the open unit ball. -/
  small : ‖algebraMap E A π‖ < 1
  /-- Its norm is the greatest norm strictly less than one. -/
  maximal : ∀ x : E, ‖algebraMap E A x‖ < 1 → ‖algebraMap E A x‖ ≤ ‖algebraMap E A π‖

/-- For integral parameters and a uniformizer as constant coefficient,
the sparse polynomial really is minimal. -/
theorem exists_test_root [IsSepClosed A] (hp : p.Prime) (hp' : ‖(p : A)‖ < 1)
    {b c π : E} (hπ : Parameter E A π)
    (hb : ‖algebraMap E A b‖ ≤ ‖algebraMap E A π‖)
    (hc : ‖algebraMap E A c‖ ≤ ‖algebraMap E A π‖) (h₀ : (p : E) = 0 → c ≠ 0) :
    ∃ z : A, PowerGap E z (p ^ 2) ∧ testPoly p b c π = minpoly E z := by
  obtain ⟨z, hz⟩ := testPoly_root (A := A) hp hp' b c π h₀
  have he := hz
  rw [testPoly_eval, sub_eq_zero] at he
  obtain ⟨hs, hn⟩ := root_norm hp hπ.pos hπ.small hb hc he
  have ht : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro h
    rw [h, norm_zero, zero_pow (pow_ne_zero _ hp.ne_zero)] at hn
    exact hπ.pos.ne hn)
  have hg : PowerGap E z (p ^ 2) := ⟨ht, hs, fun x hx ↦ (hπ.maximal x hx).trans_eq hn.symm⟩
  obtain ⟨hm, hd⟩ := testPoly_monic hp b c π
  exact ⟨z, hg, hg.minpoly_eq _ hm hd hz⟩

/-- Each zero of the linearized part in the unit ball gives a nearby
translate among the conjugates of the test root. -/
theorem test_translation [Normal E A] (hp : p.Prime) {b c π : E}
    (hb : ‖algebraMap E A b‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hm : testPoly p b c π = minpoly E z)
    {t : ℝ} (ht : 0 < t) (hp' : ‖(p : A)‖ ≤ t ^ (p ^ 2))
    {y : A} (hy : ‖y‖ ≤ 1)
    (he : linearized p (algebraMap E A b) (algebraMap E A c) y = 0) :
    ∃ g : Gal(A/E), ‖g z - (z + y)‖ ≤ t := by
  apply close_conjugate z ht
  rw [← hm, testPoly_eval, (testPoly_monic hp b c π).2]
  have hv := minpoly.aeval E z
  rw [← hm, testPoly_eval, sub_eq_zero] at hv
  rw [← hv]
  exact (linearized_error hp hb hz hy he).trans hp'

end Nyll.NeukirchUchida.Local.Rigidity
