/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Odd support and conjugation

An intertwining vector in the group algebra modulo two has a fixed point in
its support when its augmentation is nonzero and the two images have exponent
two. Only the image of the acting group needs to be a 2-group.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

variable {G T : Type*} [Group G] [Fintype G] [Group T]

omit [Group G] in
private lemma odd_support {b : G → ZMod 2} (hb : ∑ t, b t ≠ 0) :
    ¬2 ∣ Nat.card {t : G // b t = 1} := by
  classical
  have he (z : ZMod 2) : (if z = 1 then 1 else 0 : ZMod 2) = z := by
    revert z
    decide
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype, ← ZMod.natCast_eq_zero_iff,
    ← Finset.sum_boole, show (fun x ↦ if b x = 1 then (1 : ZMod 2) else 0) = b from
      funext fun x ↦ he (b x)]

/-- The two homomorphisms agree up to a single conjugation when their joint
left-right action preserves an odd support. -/
theorem conjugate_of_odd_support (l r : T →* G)
    (hl : ∀ x, l x ^ 2 = 1) (hr : ∀ x, r x ^ 2 = 1)
    (b : G → ZMod 2) (hb : ∑ t, b t ≠ 0)
    (h : ∀ x t, b (l x * t * (r x)⁻¹) = b t) :
    ∃ q : G, ∀ x, l x = q * r x * q⁻¹ := by
  let V := (l.prod r).range
  let S := {t : G // b t = 1}
  have hV : IsPGroup 2 V := by
    rintro ⟨_, x, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    change ((l x, r x) : G × G) ^ (2 ^ 1 : ℕ) = 1
    simp only [pow_one, Prod.pow_mk, hl, hr, Prod.ext_iff, Prod.fst_one, Prod.snd_one, and_self]
  let act (v : V) (s : S) : S := ⟨v.val.1 * s.val * v.val.2⁻¹, by
    obtain ⟨x, hx⟩ := v.property
    rw [← hx]
    exact (h x s).trans s.property⟩
  let : MulAction V S := {
    smul := act
    one_smul := by
      intro s
      exact Subtype.ext (show (1 : G) * s.val * 1⁻¹ = s.val by simp only [one_mul, inv_one,
        mul_one])
    mul_smul := by
      intro u v s
      apply Subtype.ext
      change u.val.1 * v.val.1 * s.val * (u.val.2 * v.val.2)⁻¹ =
        u.val.1 * (v.val.1 * s.val * v.val.2⁻¹) * u.val.2⁻¹
      simp only [mul_assoc, mul_inv_rev] }
  obtain ⟨q, hq⟩ := hV.nonempty_fixed_point_of_prime_not_dvd_card S (odd_support hb)
  refine ⟨q.val, fun x ↦ ?_⟩
  have ht : l x * q.val * (r x)⁻¹ = q.val :=
    congrArg Subtype.val (MulAction.mem_fixedPoints.mp hq ⟨_, x, rfl⟩)
  exact eq_mul_inv_iff_mul_eq.mpr (mul_inv_eq_iff_eq_mul.mp ht)

end Nyll.NeukirchUchida.ArithmeticPlaces
