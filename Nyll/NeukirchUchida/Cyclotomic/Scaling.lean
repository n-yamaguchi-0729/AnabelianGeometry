/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Steinberg
public import Nyll.NeukirchUchida.Cyclotomic.Invariant

/-! # Rigidity prevents nontrivial rescaling of a radical character -/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {K E A : Type*} [Field K] [Field E] [Field A] [Algebra K A]
    {i : E →+* A} {ζ : A} {σ τ : Gal(A/K)} {p : ℕ} [Fact p.Prime]
    {f g : E → ZMod p}

variable [IsAlgClosed A] [Algebra.IsIntegral K A] {ρ : Gal(A/K)} {a : ℕ}

/-- Conjugation by a power scales the exponent character contragrediently. -/
theorem Exponents.scale (hf : Exponents i ζ τ f)
    (hs : Fixes σ p) (hc : PowerCongruence σ τ a p) {x y : E}
    (he : σ (i x) = i y) : f x = f y * a := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i x) (Fact.out : p.Prime).pos
  have hv : σ u ^ p = i y := by rw [← map_pow, hu, he]
  obtain ⟨n, hn, h⟩ := hc.exists_apply (σ u)
  change σ (τ (σ.symm (σ u))) = (τ ^ n) (σ u) at h
  rw [σ.symm_apply_apply, hf.ratio _ _ hu, map_mul, map_pow, hs _ hf.prim.pow_eq_one] at h
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero] at he
    have hy : y = 0 := i.injective (he.symm.trans (map_zero i).symm)
    rw [hx, hy, hf.zero, zero_mul]
  rw [pow_apply_of_fixed_ratio (hf.ratio y _ hv)
    (by rw [map_pow, hf.fix _ hf.prim.pow_eq_one]), ← pow_mul] at h
  have hm := hf.eq_cast (a := (f y).val * n) hx hu (σ.injective (by
    rw [hf.ratio x u hu, map_mul, map_mul, map_pow, map_pow, hs _ hf.prim.pow_eq_one, h]))
  rw [← ZMod.natCast_eq_natCast_iff] at hn
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val, hn] at hm

/-- A finite orbit action preserving a Kummer line scales it trivially if its
Steinberg partner detects a fixed cyclotomic class. -/
theorem Exponents.no_scaling (hf : Exponents i ζ τ f) (hg : Exponents i ζ ρ g)
    (h : RadicalCommute i ρ τ p) (ho : Odd p)
    (hs : Fixes σ p) (hc : PowerCongruence σ τ a p)
    (s : E ≃+* E) (he : ∀ x, σ (i x) = i (s x))
    (hor : ∀ x, ∃ n : ℕ, 0 < n ∧ (s^[n]) x = x)
    {w x : E} {r : ℕ} (hw : w ^ (p ^ r) = 1) (hsw : s w = w)
    (hwf : f w = 0) (hwg : g w ≠ 0) (hx : f x ≠ 0) : a ≡ 1 [MOD p] := by
  have sc (y : E) := hf.scale hs hc (he y)
  have ha : (a : ZMod p) ≠ 0 := fun e ↦ hx (by rw [sc x, e, mul_zero])
  by_contra hn
  have ha' : (a : ZMod p) ≠ 1 := by
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at hn
  have fixed (y : E) (hsy : s y = y) : f y = 0 := by
    by_contra hy
    exact ha' ((mul_right_eq_self₀.trans (or_iff_left hy)).mp (by
      simpa only [hsy] using (sc y).symm))
  have hr := h.steinberg hf hg |>.rigid (hf.log ho) (hg.log ho) hw hwf
    (fixed _ (by rw [map_sub, map_one, hsw])) hwg
  have h₂ : (2 : ZMod p) ≠ 0 := by
    have hne : p ≠ 2 := fun e ↦ (by decide : ¬Odd 2) (e ▸ ho)
    simpa only [Nat.cast_ofNat] using (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd))
  have hi := invariant_of_rigid h₂ (hf.log ho) hr s hor (fun y ↦ by
    rw [sc y, mul_eq_zero, or_iff_left ha]) x
  exact ha' ((mul_right_eq_self₀.trans (or_iff_left hx)).mp (by simpa only [hi] using (sc x).symm))

end Nyll.NeukirchUchida.Cyclotomic
