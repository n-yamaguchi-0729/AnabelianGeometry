/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.LiftedRadical

/-! # Two power identities over the geometric field -/

public section

namespace Nyll.NeukirchUchida.Positive

open AbFaithfulness Nyll.NeukirchUchida.Cyclotomic

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
    {ℓ s r a : ℕ} [hp : Fact ℓ.Prime] {H : OpenSubgroup Gal(S/K)}
    {E : IntermediateField K S} {σ : Gal(S/K)}

/-- A lift must simultaneously represent the original class modulo
the small power and transform by the cyclotomic exponent modulo the
large power. Both equalities hold inside the same field. -/
theorem power_witness (hf : FormalHilbert90 (1 : Orientation ℓ Gal(S/K)))
    (hs : 1 ≤ s) (hi : ∀ g : Gal(S/E), g.restrictScalars K ∈ H)
    (hH : ∀ g ∈ H, Fixes g (ℓ ^ s)) (hE : ∀ g : Gal(S/E), Fixes g (ℓ ^ (s + r)))
    (hσ : σ ∈ H) (e : Gal(E/K)) (h : ∀ x : E, (e x : S) = σ x)
    (ha : ∀ y : S, y ^ ℓ ^ (s + r) = 1 → σ y = y ^ a)
    [IsSepClosed S] [NeZero (ℓ : S)] {x : K} (hx : x ≠ 0) :
    ∃ y b c : E, y ≠ 0 ∧ y = b ^ ℓ ^ s * algebraMap K E x ∧
      e y = c ^ ℓ ^ (s + r) * y ^ a := by
  have hn (i : ℕ) : NeZero ((ℓ ^ i : ℕ) : S) := by
    rw [Nat.cast_pow]
    exact ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have := hn s
  have := hn (s + r)
  obtain ⟨u, hu⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K S x) (ℓ ^ s)
  have hu' : u ≠ 0 := by
    intro he
    rw [he, zero_pow (pow_pos hp.out.pos s).ne'] at hu
    exact (map_ne_zero _ |>.mpr hx) hu.symm
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot S (ℓ ^ (s + r))
  let ζ : Sˣ := Units.mk0 w (hw.ne_zero (pow_pos hp.out.pos _).ne')
  have hζ : IsPrimitiveRoot ζ (ℓ ^ (s + r)) := IsPrimitiveRoot.coe_units_iff.mp hw
  obtain ⟨z, hz, hfix⟩ := lifted_radical hf hs hi hH hE hσ e h ha hu'
    (fun g _ ↦ by rw [hu, g.commutes]) hζ
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) _).mpr
    (fun g ↦ (hfix g).1)
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) _).mpr
    (fun g ↦ (hfix g).2.1)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) _).mpr
    (fun g ↦ (hfix g).2.2)
  have hy' : y ≠ 0 := (map_ne_zero (algebraMap E S)).mp (hy.trans_ne (pow_ne_zero _ hz))
  refine ⟨y, b, c, hy', ?_, ?_⟩
  · apply (algebraMap E S).injective
    rw [map_mul, map_pow, hb, div_pow, hu, ← IsScalarTower.algebraMap_apply,
      div_mul_cancel₀ _ ((map_ne_zero _).mpr hx), hy, ← pow_mul, ← pow_add, Nat.add_comm r s]
  apply (algebraMap E S).injective
  have he : algebraMap E S (e y) = σ (algebraMap E S y) := h y
  rw [he, map_mul, map_pow, map_pow, hc, hy, div_pow, pow_right_comm z a,
    map_pow, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hz))]

end Nyll.NeukirchUchida.Positive
