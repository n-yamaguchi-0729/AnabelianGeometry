/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Norm

/-! # The Steinberg relation from a two-step commutator -/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {K E A : Type*} [Field K] [Field E] [Field A] [Algebra K A]
    {i : E →+* A} {ζ : A} {σ τ : Gal(A/K)} {p : ℕ} [Fact p.Prime]
    {f g : E → ZMod p}

theorem Exponents.power (hf : Exponents i ζ τ f) (hg : Exponents i ζ σ g)
    {x : E} {u : A} (hu : u ^ p = i x) {m : ℕ} (he : σ u = (τ ^ m) u) :
    g x = f x * m := by
  by_cases hx : x = 0
  · rw [hx, hg.zero, hf.zero, zero_mul]
  have h := hg.eq_cast (a := (f x).val * m) hx hu (by
    rw [he, pow_apply_of_fixed_ratio (hf.ratio x u hu)
      (by rw [map_pow, hf.fix _ hf.prim.pow_eq_one]), pow_mul])
  rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h

variable [IsAlgClosed A]

private theorem comparison (h : RadicalCommute i σ τ p)
    (hf : Exponents i ζ τ f) (hg : Exponents i ζ σ g) {x : E} (hx : f x ≠ 0) :
    f x * g (1 - x) = g x * f (1 - x) := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i x) hp.pos
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (1 - u) hp.pos
  have hr := hf.prim.pow_of_coprime (f x).val (Nat.coprime_comm.mp
    (hp.coprime_iff_not_dvd.mpr (by
      rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
      exact hx)))
  obtain ⟨m, -, hm⟩ := hr.eq_pow_of_pow_eq_one (show (ζ ^ (g x).val) ^ p = 1 by
    rw [pow_right_comm, hf.prim.pow_eq_one, one_pow])
  have ht : τ (ζ ^ (f x).val) = ζ ^ (f x).val := by rw [map_pow, hf.fix _ hf.prim.pow_eq_one]
  have he : σ u = (τ ^ m) u := by
    rw [pow_apply_of_fixed_ratio (hf.ratio x u hu) ht, hm, hg.ratio x u hu]
  have hw := radical_prod hr ht (hf.ratio x u hu) hv
  rw [hu, ← map_one i, ← map_sub] at hw
  have he' := h.compare_prod hf (x := x) (v := v) (by rw [hv, sub_sub_cancel, hu]) m
    (by rw [hv, map_sub, map_sub, map_one, map_one, he])
  rw [hf.power hg hu he, hf.power hg hw he']
  ac_rfl

/-- The Steinberg identity for two automorphisms commuting on the indicated
radicals, proved by taking the orbit product of a root of `1 - u`. -/
theorem RadicalCommute.steinberg (h : RadicalCommute i σ τ p)
    (hf : Exponents i ζ τ f) (hg : Exponents i ζ σ g) : Steinberg f g := by
  intro x
  by_cases hx : f x = 0
  · by_cases hy : g x = 0
    · rw [hx, hy, zero_mul, zero_mul]
    exact (comparison h.symm hg hf hy).symm
  exact comparison h hf hg hx

end Nyll.NeukirchUchida.Cyclotomic
