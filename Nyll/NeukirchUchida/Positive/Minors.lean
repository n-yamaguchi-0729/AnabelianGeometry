/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.RootCoordinates
import Mathlib.Tactic.LinearCombination

/-! # Recovering Fermat points from the coordinates of their roots -/

public section

namespace Nyll.NeukirchUchida.Positive

open Module

namespace Fermat

variable {F A : Type*} [Field F] [Field A] [Algebra F A]
    {J : Type*} (b : Basis J F A) {σ : F →+* A} {q : ℕ}
    (hr : ∀ a : F, σ (a ^ q) = algebraMap F A a)
    {d z : F} (hd : d ≠ 0) (hz : z ≠ 0)

include hr hd hz in
private theorem root_ratio {x c : F}
    (h : ∀ i, d * b.coord i (σ (z * x)) = c * (d * b.coord i (σ z))) : c ^ q = x := by
  have he : σ (z * x) = c • σ z := by
    apply b.ext_elem
    intro i
    rw [← b.coord_apply, ← b.coord_apply, map_smul, smul_eq_mul]
    exact mul_left_cancel₀ hd ((h i).trans (mul_left_comm c d _))
  apply σ.injective
  apply mul_right_cancel₀ ((map_ne_zero σ).mpr hz)
  rw [hr, ← Algebra.smul_def, ← he, map_mul, mul_comm]

include hr hd hz in
/-- A nonzero two by two minor exists unless both affine coordinates are
`q`-th powers. The equations only involve the roots of a homogeneous triple. -/
theorem minor {x y : F} (h : x ^ (q + 1) + y ^ (q + 1) = 1)
    (hp : ¬ ∃ u v : F, u ^ q = x ∧ v ^ q = y) :
    let X := fun i ↦ d * b.coord i (σ (z * x))
    let Y := fun i ↦ d * b.coord i (σ (z * y))
    let Z := fun i ↦ d * b.coord i (σ z)
    (∀ i, x * X i + y * Y i = Z i) ∧
      ∃ i j, X i * Y j - X j * Y i ≠ 0 := by
  intro X Y Z
  have he : x • σ (z * x) + y • σ (z * y) = σ z := by
    rw [Algebra.smul_def, Algebra.smul_def, ← hr, ← hr, ← map_mul, ← map_mul, ← map_add]
    apply congrArg σ
    rw [mul_left_comm, mul_left_comm (y ^ q), ← mul_add, ← pow_succ, ← pow_succ, h, mul_one]
  have eq (i : J) : x * X i + y * Y i = Z i := by
    have hi := congrArg (b.coord i) he
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hi
    unfold X Y Z
    rw [mul_left_comm x, mul_left_comm y, ← mul_add, hi]
  refine ⟨eq, ?_⟩
  by_contra! hall
  have hZ : ∃ j, Z j ≠ 0 := by
    by_contra! h₀
    apply (map_ne_zero σ).mpr hz
    apply b.ext_elem
    intro i
    rw [← b.coord_apply, ← b.coord_apply, map_zero]
    exact (mul_eq_zero.mp (h₀ i)).resolve_left hd
  obtain ⟨j, hj⟩ := hZ
  refine hp ⟨X j / Z j, Y j / Z j, root_ratio b hr hd hz ?_, root_ratio b hr hd hz ?_⟩
  · intro i
    change X i = _ * Z i
    rw [div_mul_eq_mul_div, eq_div_iff hj, ← eq i, ← eq j]
    linear_combination y * hall i j
  intro i
  change Y i = _ * Z i
  rw [div_mul_eq_mul_div, eq_div_iff hj, ← eq i, ← eq j]
  linear_combination -x * hall i j

end Fermat

end Nyll.NeukirchUchida.Positive
