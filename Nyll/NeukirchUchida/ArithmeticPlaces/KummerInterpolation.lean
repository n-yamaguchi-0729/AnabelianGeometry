/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.KummerSeparator

/-!
# Incompatible Kummer actions at two stable primes

A p-th power interpolating between two p-th powers at distinct primes has
a root with the prescribed action at both. Choosing the second p-th power
to be one shows the first root is fixed as well.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField
open scoped Pointwise

variable {A : Type*} [Field A] {p : ℕ}

private theorem interpolation_identity (a b u v z r t : A) (hu : u ≠ 0)
    (hz : (a ^ 2 + b ^ 2) * z ^ p = a ^ 2 * v ^ p + b ^ 2 * u ^ p)
    (hab : a * b = r * u ^ p * t) :
    ((a ^ 2 + b ^ 2) * b) * ((z / u) ^ p - 1) = r * (a * (t * (v ^ p - u ^ p))) := by
  rw [div_pow, div_sub_one (pow_ne_zero p hu), ← mul_div_assoc,
    div_eq_iff (pow_ne_zero p hu)]
  linear_combination b * hz + a * (v ^ p - u ^ p) * hab

variable [CharZero A] {σ : Gal(A/ℚ)} {P Q : Ideal (𝓞 A)} [P.IsPrime] [Q.IsPrime]

private theorem fixed_of_interpolation (hp : p.Prime) {ζ : 𝓞 A} (hζ : IsPrimitiveRoot ζ p)
    (hP : σ ∈ MulAction.stabilizer Gal(A/ℚ) P) (hσζ : σ ζ = ζ)
    {a b u v : 𝓞 A} (ha : a ∈ P) (hb : b ∉ P) (hσa : σ • a = a) (hσb : σ • b = b)
    (hab : (ζ - 1) ^ p * u ^ p ∣ a * b)
    (hu : (u : A) ≠ 0) (hσu : σ ((u : A) ^ p) = (u : A) ^ p)
    {z : A} (hσz : σ (z ^ p) = z ^ p)
    (hz : ((a : A) ^ 2 + (b : A) ^ 2) * z ^ p =
      (a : A) ^ 2 * (v : A) ^ p + (b : A) ^ 2 * (u : A) ^ p) :
    σ (z / u) = z / u := by
  let d := (a ^ 2 + b ^ 2) * b
  have hnd : d ∉ P := by
    intro hd
    have hm := (Ideal.IsPrime.mem_or_mem inferInstance hd).resolve_right hb
    exact hb (Ideal.IsPrime.mem_of_pow_mem inferInstance 2
      ((P.add_mem_iff_right (P.pow_mem_of_mem ha 2 (by decide))).mp hm))
  have hσd : σ • d = d := by
    let f := MulSemiringAction.toRingHom _ (𝓞 A) σ
    change f ((a ^ 2 + b ^ 2) * b) = _
    rw [map_mul, map_add, map_pow, map_pow, show f a = a from hσa, show f b = b from hσb]
  obtain ⟨t, ht⟩ := hab
  let c := a * (t * (v ^ p - u ^ p))
  have hc : c ∈ P := P.mul_mem_right _ ha
  have hid : (d : A) * ((z / u) ^ p - 1) = ((ζ : A) - 1) ^ p * (c : A) := by
    simp only [d, c, RingOfIntegers.coe_eq_algebraMap, map_mul, map_add, map_sub, map_pow]
    apply interpolation_identity _ _ _ _ _ _ _ hu hz
    simpa only [map_mul, map_pow, map_sub, map_one] using congrArg (algebraMap (𝓞 A) A) ht
  refine fixed_of_radical_congruence hp hζ hP hσζ hnd (congrArg RingOfIntegers.val hσd)
    (P.mul_mem_left (d ^ (p - 1)) hc) _ ?_ ?_
  · have he : (d : A) ^ p = (d : A) ^ (p - 1) * d := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    rw [he, mul_assoc, hid]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]
    ring
  rw [div_pow, map_div₀, hσz, hσu]

/-- An automorphism fixing two distinct primes and the p-th roots of unity
acts trivially on each p-th root of an invariant algebraic integer. -/
theorem fixed_of_stable_primes [IsAlgClosure ℚ A]
    (hp : P ≠ ⊥) (hq : Q ≠ ⊥) (hne : P ≠ Q)
    (hP : σ ∈ MulAction.stabilizer Gal(A/ℚ) P) (hQ : σ ∈ MulAction.stabilizer Gal(A/ℚ) Q)
    (hp' : p.Prime) {ζ : 𝓞 A} (hζ : IsPrimitiveRoot ζ p) (hσζ : σ ζ = ζ)
    (u : 𝓞 A) (hσu : σ ((u : A) ^ p) = (u : A) ^ p) : σ u = u := by
  by_cases hu : (u : A) = 0
  · rw [hu, map_zero]
  have h : u ≠ 0 := fun h ↦ hu (by rw [h]; rfl)
  have hc : (ζ - 1) ^ p * u ^ p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hζ.sub_one_ne_zero hp'.one_lt)) (pow_ne_zero _ h)
  obtain ⟨a, b, hσa, hσb, ha, hb, hb', ha', hd⟩ := invariant_factors hp hq hne hQ _ hc
  let d := (a : A) ^ 2 + (b : A) ^ 2
  have hnd : d ≠ 0 := by
    intro hd
    have hm : a ^ 2 + b ^ 2 = (0 : 𝓞 A) := RingOfIntegers.ext hd
    exact hb (Ideal.IsPrime.mem_of_pow_mem inferInstance 2
      ((P.add_mem_iff_right (P.pow_mem_of_mem ha 2 (by decide))).mp (hm ▸ P.zero_mem)))
  let w := ((a : A) ^ 2 + (b : A) ^ 2 * (u : A) ^ p) / d
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w hp'.pos
  have hσz : σ (z ^ p) = z ^ p := by
    have ha : σ a = a := congrArg RingOfIntegers.val hσa
    have hb : σ b = b := congrArg RingOfIntegers.val hσb
    rw [hz]
    unfold w d
    rw [map_div₀, map_add, map_add, map_mul, hσu, map_pow, map_pow, ha, hb]
  have hdz : d * z ^ p = (a : A) ^ 2 + (b : A) ^ 2 * (u : A) ^ p := by
    rw [hz, mul_div_cancel₀ _ hnd]
  have hfix₁ := fixed_of_interpolation (v := 1) hp' hζ hP hσζ ha hb hσa hσb hd hu hσu hσz
    (by simpa only [RingOfIntegers.coe_eq_algebraMap, map_one, one_pow, mul_one] using hdz)
  have hd' : (ζ - 1) ^ p * (1 : 𝓞 A) ^ p ∣ b * a := by
    rw [one_pow, mul_one, mul_comm b]
    exact (dvd_mul_right _ _).trans hd
  have hfix₂ := fixed_of_interpolation (u := 1) (v := u) hp' hζ hQ hσζ hb' ha' hσb hσa hd'
    (show (1 : A) ≠ 0 from one_ne_zero) (by change σ ((1 : A) ^ p) = 1 ^ p; rw [one_pow, map_one])
    hσz (by
      change ((b : A) ^ 2 + (a : A) ^ 2) * z ^ p =
        (b : A) ^ 2 * (u : A) ^ p + (a : A) ^ 2 * (1 : A) ^ p
      rw [add_comm ((b : A) ^ 2), one_pow, mul_one, add_comm _ ((a : A) ^ 2)]
      exact hdz)
  change σ (z / 1) = z / 1 at hfix₂
  rw [div_one] at hfix₂
  rw [map_div₀, hfix₂] at hfix₁
  have hnz : z ≠ 0 := by
    intro he
    rw [he, zero_pow hp'.ne_zero, mul_zero] at hdz
    have hm : a ^ 2 + b ^ 2 * u ^ p = (0 : 𝓞 A) := RingOfIntegers.ext hdz.symm
    exact ha' (Ideal.IsPrime.mem_of_pow_mem inferInstance 2
      ((Q.add_mem_iff_left (Q.mul_mem_right _ (Q.pow_mem_of_mem hb' 2 (by decide)))).mp
        (hm ▸ Q.zero_mem)))
  rw [div_eq_mul_inv, div_eq_mul_inv] at hfix₁
  exact inv_injective (mul_left_cancel₀ hnz hfix₁)

end Nyll.NeukirchUchida.ArithmeticPlaces
