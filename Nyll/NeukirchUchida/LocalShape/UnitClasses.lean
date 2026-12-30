/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Two independent unit classes in a finite residue ring

For an endomorphism of a finite abelian group the kernel and cokernel
have the same size. Two independent p-th roots of unity in a finite ring
therefore imply two independent classes of units modulo p-th powers.
-/

public section

namespace Nyll.NeukirchUchida.LocalShape

variable {p : ℕ} [Fact p.Prime]

private theorem two_classes {G : Type*} [CommGroup G] [Finite G]
    (h : p < Nat.card (powMonoidHom p : G →* G).ker) :
    ∃ u v : G, (∀ a : G, u ≠ a ^ p) ∧ ∀ (i : ℕ) (a : G), v * u ^ i ≠ a ^ p := by
  let f : G →* G := powMonoidHom p
  have he : f.range.index = Nat.card f.ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
    rw [Subgroup.index_mul_card, ← Subgroup.index_ker, Subgroup.card_mul_index]
  have hc : p < Nat.card (G ⧸ f.range) := by rw [← Subgroup.index_eq_card, he]; exact h
  have hp : p.Prime := Fact.out
  have : Nontrivial (G ⧸ f.range) := Finite.one_lt_card_iff_nontrivial.mp (hp.one_lt.trans hc)
  let q := QuotientGroup.mk' f.range
  obtain ⟨x, hx⟩ := exists_ne (1 : G ⧸ f.range)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective f.range x
  have hq (g : G) : q (g ^ p) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
  have hu : Subgroup.zpowers (q u) ≠ ⊤ := by
    rw [ne_eq, ← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers]
    exact ((orderOf_le_of_pow_eq_one hp.pos ((map_pow q u p).symm.trans (hq u))).trans_lt hc).ne
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hu)
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective f.range y
  refine ⟨u, v, fun a e ↦ hx (by rw [e]; exact hq a), fun i a e ↦ hy ?_⟩
  have hqv : q v * q u ^ i = 1 := by rw [← map_pow, ← map_mul, e, hq]
  refine ⟨-(i : ℤ), ?_⟩
  change q u ^ (-(i : ℤ)) = q v
  rw [zpow_neg, zpow_natCast]
  exact (eq_inv_of_mul_eq_one_left hqv).symm

variable {R S : Type*} [CommRing R] [CommRing S] [Finite R]

private theorem card_ker_gt (ρ : R →+* S) {z w : R} (hz : z ^ p = 1) (hw : w ^ p = 1)
    (hz' : ρ z ≠ 1) (hw' : ρ w = 1) (hw₀ : w ≠ 1) :
    p < Nat.card (powMonoidHom p : Rˣ →* Rˣ).ker := by
  have hp : p.Prime := Fact.out
  obtain ⟨z, rfl⟩ := (isUnit_pow_iff hp.ne_zero).mp
    (show IsUnit (z ^ p) by rw [hz]; exact isUnit_one)
  obtain ⟨w, rfl⟩ := (isUnit_pow_iff hp.ne_zero).mp
    (show IsUnit (w ^ p) by rw [hw]; exact isUnit_one)
  let H := (powMonoidHom p : Rˣ →* Rˣ).ker
  let a : H := ⟨z, Units.ext hz⟩
  let b : H := ⟨w, Units.ext hw⟩
  have hb : b ≠ 1 := fun h ↦ hw₀ (congrArg (fun x : H ↦ (x.val : R)) h)
  have ho : orderOf b = p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one
      (show b ^ p = 1 from Subtype.ext b.property))).resolve_left (mt orderOf_eq_one_iff.mp hb)
  by_contra! h
  have he : Nat.card H = p := le_antisymm h (ho ▸ orderOf_le_card (x := b))
  obtain ⟨i, hi⟩ := mem_powers_of_prime_card he (g' := a) hb
  have hi' : (w : R) ^ i = z := congrArg (fun x : H ↦ (x.val : R)) hi
  exact hz' (by rw [← hi', map_pow, hw', one_pow])

/-- A pair of p-th roots separated by reduction at a lower level provides
two independent classes of units modulo p-th powers. -/
theorem units_of_two_roots (ρ : R →+* S) {z w : R} (hz : z ^ p = 1) (hw : w ^ p = 1)
    (hz' : ρ z ≠ 1) (hw' : ρ w = 1) (hw₀ : w ≠ 1) :
    ∃ u v : Rˣ, (∀ a : R, (u : R) ≠ a ^ p) ∧
      ∀ (i : ℕ) (a : R), (v : R) * (u : R) ^ i ≠ a ^ p := by
  obtain ⟨u, v, hu, hv⟩ := two_classes (card_ker_gt ρ hz hw hz' hw' hw₀)
  have lift {x : Rˣ} {a : R} (h : (x : R) = a ^ p) : ∃ b : Rˣ, x = b ^ p := by
    obtain ⟨b, rfl⟩ := (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
      (h ▸ x.isUnit : IsUnit (a ^ p))
    exact ⟨b, Units.ext h⟩
  exact ⟨u, v, fun _ h ↦ (lift h).elim hu,
    fun i _ h ↦ (lift (x := v * u ^ i) h).elim (hv i)⟩

end Nyll.NeukirchUchida.LocalShape
