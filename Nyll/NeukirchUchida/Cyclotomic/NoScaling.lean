/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.GroupTest
public import Nyll.NeukirchUchida.Cyclotomic.Joint
public import Nyll.NeukirchUchida.Cyclotomic.Scaling

/-! # Cyclotomic rigidity for the normalizer of an inertia generator -/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A] [CharZero K]
    {σ τ ρ : Gal(A/K)} {a b p : ℕ} [Fact p.Prime]

/-- A power congruence of order `p` for the normalizer is trivial if it fixes
the cyclotomic layer just below the first one moved by its commuting partner. -/
theorem PowerCongruence.trivial_aux (h : PowerCongruence σ τ a p)
    (h' : PowerCongruence σ⁻¹ τ b p) (hm : Commute σ ρ)
    (hc : PowerCongruence ρ τ 1 (p ^ 2)) (ho : Odd p)
    (ht : ∀ n, Fixes τ (p ^ n)) (hs : Fixes σ p) (hr : Fixes ρ p)
    {r : ℕ} (hs' : Fixes σ (p ^ r)) (hr' : Fixes ρ (p ^ r))
    {z u : A} (hz : z ^ (p ^ (r + 1)) = 1) (hn : ρ z ≠ z)
    (hu : ρ (u ^ p) = u ^ p) (hu' : τ (u ^ p) = u ^ p) (hnu : τ u ≠ u) :
    a ≡ 1 [MOD p] := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A p
  let i := (joint ρ τ).subtype
  have hp : Fixes τ p := by simpa only [pow_one] using ht 1
  have hρ (x : joint ρ τ) : ρ (i x) = i x := x.property.1
  have hτ (x : joint ρ τ) : τ (i x) = i x := x.property.2
  obtain ⟨f, hf⟩ := exists_exponents i hζ hp hτ
  obtain ⟨g, hg⟩ := exists_exponents i hζ hr hρ
  obtain ⟨s, he⟩ := exists_joint_equiv h h' hm
  have hw : (z ^ p) ^ (p ^ r) = 1 := by rw [← pow_mul, ← pow_succ', hz]
  let w : joint ρ τ := ⟨z ^ p, hr' _ hw, ht r _ hw⟩
  let x : joint ρ τ := ⟨u ^ p, hu, hu'⟩
  exact hf.no_scaling hg (hc.radicalCommute hρ hτ hp) ho hs h s he (finite_orbits i s he)
    (w := w) (x := x) (show w ^ (p ^ r) = 1 from Subtype.ext hw)
    (Subtype.ext ((he w).symm.trans (hs' _ hw)))
    ((hf.zero_iff (u := z) rfl).mpr (ht _ _ hz))
    ((hg.zero_iff (u := z) rfl).not.mpr hn)
    ((hf.zero_iff (u := u) rfl).not.mpr hnu)


/-- If a commuting partner acts nontrivially on the tower, it detects
any proposed rescaling already at the bottom layer. -/
theorem PowerCongruence.trivial_of_commuting (h : PowerCongruence σ τ a p)
    (h' : PowerCongruence σ⁻¹ τ b p) (hm : Commute σ ρ)
    (hc : PowerCongruence ρ τ 1 (p ^ 2)) (ho : Odd p) (ht : ∀ n, Fixes τ (p ^ n))
    (hs : Fixes σ p) (hr : Fixes ρ p) (hn : ∃ n, ¬Fixes ρ (p ^ n))
    {u : A} (hu : ρ (u ^ p) = u ^ p) (hu' : τ (u ^ p) = u ^ p) (hnu : τ u ≠ u) :
    a ≡ 1 [MOD p] := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := hn
  induction n with
  | zero =>
    exfalso
    apply hn
    intro z hz
    rw [pow_zero, pow_one] at hz
    rw [hz, map_one]
  | succ n ih =>
    by_cases he : Fixes ρ (p ^ n)
    · unfold Fixes at hn
      push Not at hn
      obtain ⟨z, hz, hne⟩ := hn
      have h₀ : PowerCongruence (σ ^ (p ^ n))⁻¹ τ (b ^ (p ^ n)) p := by
        rw [← inv_pow]
        exact h'.pow_conjugator _
      have e := (h.pow_conjugator (p ^ n)).trivial_aux h₀ (hm.pow_left _) hc ho ht
        (hs.pow _) hr (hs.pow_prime_power hp.ne_zero n) he hz hne hu hu' hnu
      rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card_pow,
        ZMod.natCast_eq_natCast_iff] at e
    exact ih he

end Nyll.NeukirchUchida.Cyclotomic
