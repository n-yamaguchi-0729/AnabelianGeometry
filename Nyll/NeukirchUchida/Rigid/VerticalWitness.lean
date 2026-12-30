/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.VerticalOpen
public import Nyll.NeukirchUchida.Rigid.VerticalResidue
public import Nyll.NeukirchUchida.Rigid.Conjugator

/-!
# A cyclotomic witness against vertical restriction

If one arithmetic image is open and the other stabilizes a prime, the
second kernel on roots of unity fails to be contained in the first for
arbitrarily large odd primes.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open NumberField MulAction Horizontal Nyll.NeukirchUchida.Cyclotomic
open scoped Pointwise

variable {Ω K L A B : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]

/-- Compare the two actions after killing the Frobenius action by the half power. -/
theorem vertical_witness (i : Ω →+* A) (j : Ω →+* B)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (D : Subgroup Gal(A/K))
    (ho : IsOpen (D.map (constantsAction K i) : Set Gal(Ω/ℚ)))
    (P : Ideal (𝓞 Ω)) [P.IsPrime] (hn : P.under ℤ ≠ ⊥)
    (hD : ∀ g ∈ D, constantsAction L j (φ g) ∈ stabilizer Gal(Ω/ℚ) P) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ g ∈ D, ¬Fixes g p ∧ Fixes (φ g) p := by
  let q := Ideal.absNorm (P.under ℤ)
  let H : OpenSubgroup Gal(Ω/ℚ) := ⟨D.map (constantsAction K i), ho⟩
  have hq : 0 < q := Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hn)
  obtain ⟨p, hp, -, hN, hc, _, ⟨g, hg, rfl⟩, he⟩ := open_vertical_prime H hq (max N q)
  have : NeZero p := ⟨hp.ne_zero⟩
  let d := (p - 1) / 2
  refine ⟨p, hp, (le_max_left _ _).trans_lt hN, g ^ d, D.pow_mem hg d, ?_, ?_⟩
  · rw [← fixes_constants_iff i, map_pow]
    exact he
  · rw [map_pow, ← fixes_constants_iff j, map_pow]
    exact stabilizer_fixes_pow P hn hp ((le_max_right _ _).trans_lt hN) hc (hD g hg)

end Nyll.NeukirchUchida.Rigid
