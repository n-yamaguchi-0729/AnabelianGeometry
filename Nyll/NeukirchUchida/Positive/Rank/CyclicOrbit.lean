/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ResidueAction
public import Nyll.NeukirchUchida.Positive.Rank.InertiaRadical
public import Mathlib.GroupTheory.GroupAction.Period
public import Mathlib.FieldTheory.Finite.Basic

/-! # A cyclic residue action cannot separate two independent prime radicals -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing MulAction Nyll.NeukirchUchida.Cyclotomic

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- If the action on two marked points factors through a finite
cyclic group and has exponent dividing a prime, moving the first
point forces its stabilizer to fix the second point as well. -/
theorem cyclic_stabilizer {G H X : Type*} [Group G] [Group H] [MulAction G X]
    [Finite H] [IsCyclic H] (f : G →* H) {x y : X}
    (hk : ∀ g ∈ f.ker, g • x = x ∧ g • y = y)
    (hp : ∀ g : G, g ^ ℓ • x = x ∧ g ^ ℓ • y = y)
    {s t : G} (hs : s • x ≠ x) (ht : t • x = x) : t • y = y := by
  obtain ⟨⟨r, g, rfl⟩, hr⟩ := IsCyclic.exists_monoid_generator (α := f.range)
  have he (a : G) : ∃ i : ℕ, g ^ i • x = a • x ∧ g ^ i • y = a • y := by
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hr (f.rangeRestrict a))
    have hc : f (g ^ i) = f a := by
      rw [map_pow]
      exact congrArg Subtype.val hi
    obtain ⟨hx, hy⟩ := hk (a⁻¹ * g ^ i) (by rw [MonoidHom.mem_ker, map_mul, map_inv, hc,
      inv_mul_cancel])
    rw [mul_smul, inv_smul_eq_iff] at hx hy
    exact ⟨i, hx, hy⟩
  have hd := pow_smul_eq_iff_period_dvd.mp (hp g).1
  have hper : period g x = ℓ := by
    rcases (Nat.dvd_prime hℓ.out).mp hd with h | h
    · obtain ⟨i, hi, _⟩ := he s
      exact False.elim (hs (hi.symm.trans
        (pow_smul_eq_iff_period_dvd.mpr (by rw [h]; exact one_dvd i))))
    exact h
  obtain ⟨i, hx, hy⟩ := he t
  have hi := pow_smul_eq_iff_period_dvd.mp (hx.trans ht)
  rw [hper] at hi
  exact hy.symm.trans (pow_smul_eq_iff_period_dvd.mpr
    (dvd_trans (pow_smul_eq_iff_period_dvd.mp (hp g).2) hi))

variable {L C : Type*} [Field L] [Field C] [Algebra L C]

omit hℓ in
private theorem prime_power_fixed {z : C} (hz : z ≠ 0)
    {t : Gal(C/L)} (hf : Fixes t ℓ) (ht : t (z ^ ℓ) = z ^ ℓ) : (t ^ ℓ) z = z := by
  have he : (t z / z) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, ht, div_self (pow_ne_zero _ hz)]
  rw [pow_apply_of_fixed_ratio (div_mul_cancel₀ (t z) hz).symm (hf _ he), he, one_mul]

variable {p : ℕ} [Fact p.Prime] [CharP C p] {W : ValuationSubring C}
    [Finite (ResidueField W)]

include p in
/-- At a place with finite residue there is only one unramified
prime direction. All automorphisms preserving the place and fixing
one moved prime radical must fix any other unit radical. -/
theorem finite_residue_radicals (s t : W.decompositionSubgroup L)
    (hf : ∀ g : Gal(C/L), Fixes g ℓ)
    {x y : C} (hx : W.valuation x = 1) (hy : W.valuation y = 1)
    (hs : s.val (x ^ ℓ) = x ^ ℓ) (hm : s.val x ≠ x) (ht : t.val x = x)
    (hs' : s.val (y ^ ℓ) = y ^ ℓ) (ht' : t.val (y ^ ℓ) = y ^ ℓ) :
    t.val y = y := by
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  let H := stabilizer (W.decompositionSubgroup L) (x ^ ℓ) ⊓
    stabilizer (W.decompositionSubgroup L) (y ^ ℓ)
  let f := (Horizontal.residueAction L W).comp H.subtype
  let a : H := ⟨s, hs, hs'⟩
  have ht₀ : t.val (x ^ ℓ) = x ^ ℓ := by rw [map_pow, ht]
  let b : H := ⟨t, ht₀, ht'⟩
  have hk (g : H) (hg : g ∈ f.ker) : g • x = x ∧ g • y = y := by
    have hi : g.val ∈ W.inertiaSubgroup L := by
      rw [← Horizontal.residueAction_ker]
      exact hg
    exact ⟨inertia_fixed_unit (p := p) hx g.val hi g.property.1,
      inertia_fixed_unit (p := p) hy g.val hi g.property.2⟩
  have hp (g : H) : g ^ ℓ • x = x ∧ g ^ ℓ • y = y :=
    ⟨prime_power_fixed (W.valuation.ne_zero_iff.mp (hx.trans_ne one_ne_zero))
        (hf g.val.val) g.property.1,
      prime_power_fixed (W.valuation.ne_zero_iff.mp (hy.trans_ne one_ne_zero))
        (hf g.val.val) g.property.2⟩
  exact cyclic_stabilizer f hk hp (s := a) (t := b) hm ht

end Nyll.NeukirchUchida.Positive
