/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Divisibility
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The divisible torsion obstruction to lifting unramified classes

A coherent family of power classes whose divisors are divisible by their
respective exponents defines divisible torsion in the divisor class group.
If that torsion vanishes each class has a representative of divisor zero.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open KummerMap

/-- No nonzero torsion element is divisible by all positive integers. -/
def NoDivisibleTorsion (G : Type*) [AddCommGroup G] : Prop :=
  ∀ a : G, (∃ n : ℕ, n ≠ 0 ∧ n • a = 0) →
    (∀ m : ℕ, m ≠ 0 → ∃ b : G, m • b = a) → a = 0

/-- A uniform bound on the torsion exponent suffices. -/
theorem noDivisibleTorsion_of_exponent {G : Type*} [AddCommGroup G]
    {d : ℕ} (hd : d ≠ 0) (h : ∀ a : G, (∃ n : ℕ, n ≠ 0 ∧ n • a = 0) → d • a = 0) :
    NoDivisibleTorsion G := by
  rintro a ⟨n, hn, hna⟩ ha
  obtain ⟨b, rfl⟩ := ha d hd
  exact h b ⟨n * d, mul_ne_zero hn hd, by rw [mul_smul, hna]⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [HasUniqueDiv V]
    {p : ∀ n : ℕ, n ≠ 0 → Classes n K}

/-- Lift a coherent system whose orders are zero modulo each exponent to
representatives with all orders exactly zero. -/
theorem representatives_of_unramified (f : Additive Kˣ →ₗ[ℤ] V)
    (ht : NoDivisibleTorsion (V ⧸ f.range))
    (hp : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (he : ∀ n hn, ∃ (y : Kˣ) (a : V), p n hn = classOf n y ∧ f (Additive.ofMul y) = n • a) :
    ∀ n hn, ∃ y : Kˣ, p n hn = classOf n y ∧ f (Additive.ofMul y) = 0 := by
  intro n hn
  obtain ⟨y, a, hy, ha⟩ := he n hn
  have hzero : f.range.mkQ a = 0 := by
    apply ht
    · refine ⟨n, hn, ?_⟩
      rw [← map_nsmul, ← ha, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self _ _
    intro m hm
    have hnm := mul_ne_zero hn hm
    obtain ⟨u, b, hu, hb⟩ := he _ hnm
    have heq : classOf n u = classOf n y := by
      rw [← hy, ← hp _ _ hn hnm (dvd_mul_right n m), hu, reduce_classOf]
    obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp heq
    have hz' : n • Additive.ofMul z = Additive.ofMul u - Additive.ofMul y := hz
    have h := congrArg f hz'
    rw [map_nsmul, map_sub, ha, hb, mul_smul, ← smul_sub] at h
    have h' := nsmul_right_injective hn h
    refine ⟨f.range.mkQ b, ?_⟩
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub, ← h', Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hzero
  refine ⟨y / z.toMul ^ n, hy.trans ?_, ?_⟩
  · apply QuotientGroup.eq_iff_div_mem.mpr
    exact ⟨z.toMul, show z.toMul ^ n = y / (y / z.toMul ^ n) by rw [div_div_cancel]⟩
  · change f (Additive.ofMul y - n • z) = 0
    rw [map_sub, map_nsmul, ha, hz, sub_self]

end Nyll.NeukirchUchida.Horizontal
