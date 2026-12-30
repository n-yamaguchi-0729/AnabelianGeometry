/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.CyclicOrbit
public import Nyll.NeukirchUchida.Positive.Rank.CyclotomicWitness

/-! # Testing a cyclotomic obstruction after passing to a finite level -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing Nyll.NeukirchUchida.Cyclotomic

variable {L C B : Type*} [Field L] [Field C] [Field B] [Algebra L C] [Algebra L B]
    {p : ℕ} [hp : Fact p.Prime] [CharP L p]
    (i : C →+* B) {V : ValuationSubring B}

private theorem fixed_at_level {s : Gal(B/L)} {g : Gal(C/L)}
    (hc : ∀ a, i (g a) = s (i a)) {z : B} {a : C} {n : ℕ}
    (ha : i a = z ^ p ^ n) : g a = a ↔ s z = z := by
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  rw [← i.injective.eq_iff, hc, ha, map_pow]
  exact (iterateFrobenius_inj B p n).eq_iff

private theorem unit_at_level {z : B} {a : C} {n : ℕ}
    (ha : i a = z ^ n) (hz : V.valuation z = 1) :
    (V.comap i).valuation a = 1 := by
  apply (V.valuation_comap_isEquiv i).eq_one_iff_eq_one.mp
  change V.valuation (i a) = 1
  rw [ha, map_pow, hz, one_pow]

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ξ : L}

/-- A finite-residue stage cannot contain the two separated radicals,
even after taking arbitrary powers of the characteristic. Consequently
the second radical must be a nonunit at every such stage. -/
theorem radical_test_at_level [Finite (ResidueField (V.comap i))]
    (hξ : IsPrimitiveRoot ξ ℓ) (s t : Gal(B/L))
    (g r : (V.comap i).decompositionSubgroup L)
    (hg : ∀ a, i (g.val a) = s (i a)) (hr : ∀ a, i (r.val a) = t (i a))
    {x y : B} {m : ℕ} (hx : x ^ ℓ ^ m = 1) (hy : V.valuation y = 1)
    (hs : s (x ^ ℓ) = x ^ ℓ) (hm : s x ≠ x) (ht : t x = x)
    (hz : ∀ f : Gal(B/L), f (y ^ ℓ) = y ^ ℓ)
    {a b : C} {n j : ℕ} (ha : i a = x ^ p ^ n) (hb : i b = y ^ p ^ j) : t y = y := by
  have : CharP C p := charP_of_injective_ringHom (algebraMap L C).injective p
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have ha' : i (a ^ ℓ) = (x ^ ℓ) ^ p ^ n := by rw [map_pow, ha, pow_right_comm]
  have hb' : i (b ^ ℓ) = (y ^ ℓ) ^ p ^ j := by rw [map_pow, hb, pow_right_comm]
  have hu : V.valuation x = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero m hℓ.out.ne_zero)).mp
    rw [← map_pow, hx, map_one]
  apply (fixed_at_level i hr hb).mp
  exact finite_residue_radicals (p := p) g r (fixed_coordinates (A := C) hξ).2
    (unit_at_level i ha hu) (unit_at_level i hb hy)
    ((fixed_at_level i hg ha').mpr hs) (mt (fixed_at_level i hg ha).mp hm)
    ((fixed_at_level i hr ha).mpr ht) ((fixed_at_level i hg hb').mpr (hz s))
    ((fixed_at_level i hr hb').mpr (hz t))

end Nyll.NeukirchUchida.Positive
