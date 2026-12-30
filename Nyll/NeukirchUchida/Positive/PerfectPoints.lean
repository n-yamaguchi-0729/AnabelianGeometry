/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.FrobeniusOrbits
public import Nyll.NeukirchUchida.Positive.Perfection

/-! # Fermat points over the perfection of a field of finite type -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

variable {A : Type*} [Field A] {p : ℕ}

/-- Membership in a common orbit of the integral powers of Frobenius. -/
def Related (p : ℕ) (x y : A) : Prop := ∃ i j : ℕ, x ^ p ^ i = y ^ p ^ j

theorem Related.refl (p : ℕ) (x : A) : Related p x x :=
  ⟨0, 0, rfl⟩

theorem Related.symm {x y : A} (h : Related p x y) : Related p y x :=
  let ⟨i, j, he⟩ := h
  ⟨j, i, he.symm⟩

theorem Related.trans {x y z : A} (h : Related p x y) (h' : Related p y z) : Related p x z := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨u, v, huv⟩ := h'
  exact ⟨i + u, v + j, by rw [pow_add, pow_add, pow_mul, pow_mul, hij, ← huv, pow_right_comm]⟩

/-- Extending scalars to the perfection replaces nonnegative Frobenius
orbits by integral orbits. The finite set consists of values of the map
from the Fermat curve to the line. -/
theorem Fermat.finite_perfect (k F A : Type*) [Field k] [Finite k] [Field F] [Field A]
    [Algebra k F] [Algebra.EssFiniteType k F] [Algebra F A]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ s : Set A, s.Finite ∧ ∀ x ∈ perfectClosure F A, ∀ y ∈ perfectClosure F A,
      x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) = 1 →
      ∃ a ∈ s, Related p (x ^ (p ^ 2 + 1)) a := by
  obtain ⟨t, ht, h⟩ := Fermat.finite_orbits k F p
  have : CharP A p := charP_of_injective_ringHom (algebraMap F A).injective p
  let e := fun z : F ↦ algebraMap F A z ^ (p ^ 2 + 1)
  refine ⟨_, ht.image e, fun x hx y hy he ↦ ?_⟩
  obtain ⟨i, u, hu⟩ := (mem_perfectClosure_iff_pow_mem p).mp hx
  obtain ⟨j, v, hv⟩ := (mem_perfectClosure_iff_pow_mem p).mp hy
  have hm : (u ^ p ^ j) ^ (p ^ 2 + 1) + (v ^ p ^ i) ^ (p ^ 2 + 1) = 1 := by
    apply (algebraMap F A).injective
    rw [map_add, map_pow, map_pow, map_pow, map_pow, hu, hv, map_one,
      ← pow_mul x, ← pow_mul y, ← pow_add, ← pow_add, add_comm j i]
    simpa only [map_add, map_pow, map_one, iterateFrobenius_def] using
      congrArg (iterateFrobenius A p (i + j)) he
  obtain ⟨a, ha, r, hr⟩ := h _ _ hm
  refine ⟨_, ⟨a, ha, rfl⟩, i + j, r, ?_⟩
  unfold e
  rw [pow_right_comm, pow_add p i j, pow_mul x, ← hu, ← map_pow, ← hr, map_pow,
    pow_right_comm (algebraMap F A a)]

end Nyll.NeukirchUchida.Positive
