/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Torsion
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Separating quadratic subcharacters of the cyclotomic character

At distinct odd primes the kernels of the half powers are distinct.
This follows directly from the Chinese remainder theorem and the
irreducibility of the cyclotomic polynomials over the rationals.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic

variable {Ω : Type*} [Field Ω] [CharZero Ω] {n a p q : ℕ}

/-- An exponent controls the action on all powers of an automorphism. -/
theorem pow_root_action {K A : Type*} [Field K] [Field A] [Algebra K A]
    {g : Gal(A/K)} {z : A} (h : g z = z ^ a) (m : ℕ) :
    (g ^ m) z = z ^ (a ^ m) := by
  induction m with
  | zero => simp only [pow_zero, AlgEquiv.one_apply, pow_one]
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h, ← pow_mul, pow_succ' a]

/-- Kernel of the action on the roots through the power d. -/
theorem power_kernel [IsAlgClosure ℚ Ω] (n d : ℕ) [NeZero n] :
    ∃ H : Subgroup Gal(Ω/ℚ), ∀ g, g ∈ H ↔ Fixes (g ^ d) n := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  let χ := hζ.autToPow ℚ
  refine ⟨((powMonoidHom d).comp χ).ker, fun g ↦ ?_⟩
  change χ g ^ d = 1 ↔ _
  rw [← map_pow]
  have he : ζ ^ (χ (g ^ d) : ZMod n).val = (g ^ d) ζ := hζ.autToPow_spec ℚ _
  constructor
  · intro h z hz
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← he, h, ← map_one χ, hζ.autToPow_spec ℚ, AlgEquiv.one_apply]
  · intro h
    have he' := he.trans ((h _ hζ.pow_eq_one).trans (pow_one ζ).symm)
    have hc := (hζ.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp he'
    rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      Nat.cast_one] at hc
    exact Units.ext hc

variable [IsAlgClosure ℚ Ω]

private theorem automorphism (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [NeZero n] (ha : a.Coprime n) :
    ∃ g : Gal(Ω/ℚ), ∀ z : Ω, z ^ n = 1 → g z = z ^ a := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  have he : minpoly ℚ (ζ ^ a) = minpoly ℚ ζ :=
    ((hζ.pow_of_coprime a ha).minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
      (hζ.minpoly_eq_cyclotomic_of_irreducible hirr)
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root (x := ζ)
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (ζ ^ a)) (by rw [he, minpoly.aeval])
  refine ⟨g, fun z hz ↦ ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hg, pow_right_comm]

private theorem generator (hp : p.Prime) (hp₂ : 2 < p) :
    ∃ a : ℕ, a.Coprime p ∧ ¬a ^ ((p - 1) / 2) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  refine ⟨(a : ZMod p).val, ZMod.val_coe_unit_coprime a, fun he ↦ ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] at he
  have hd := orderOf_dvd_of_pow_eq_one (show a ^ ((p - 1) / 2) = 1 from Units.ext he)
  rw [ha, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hd
  exact (by omega : (p - 1) / 2 < p - 1).not_ge (Nat.le_of_dvd (by omega) hd)

/-- A quadratic subcharacter at p can be made nontrivial while fixing all
q-th roots for a different prime q. -/
theorem separate_cyclotomic (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (hp : p.Prime) (hp₂ : 2 < p) (hq : q.Prime) (hne : p ≠ q) :
    ∃ g : Gal(Ω/ℚ), ¬Fixes (g ^ ((p - 1) / 2)) p ∧ Fixes g q := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨a, ha, hn⟩ := generator hp hp₂
  obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr
    (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))) a 1
  have hc : b.Coprime (p * q) := Nat.coprime_mul_iff_right.mpr
    ⟨hb.gcd_eq.trans ha, hb'.gcd_eq.trans (Nat.coprime_one_left _)⟩
  obtain ⟨g, hg⟩ := automorphism Ω hc
  refine ⟨g, ?_, fun z hz ↦ ?_⟩
  · intro h
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω p
    have he := (pow_root_action (hg ζ (by rw [pow_mul, hζ.pow_eq_one, one_pow])) _).symm.trans
      ((h ζ hζ.pow_eq_one).trans (pow_one ζ).symm)
    have hm := (hζ.isOfFinOrder hp.ne_zero).pow_eq_pow_iff_modEq.mp he
    rw [← hζ.eq_orderOf] at hm
    exact hn ((hb.pow _).symm.trans hm)
  · rw [hg _ (by rw [Nat.mul_comm, pow_mul, hz, one_pow]), pow_eq_pow_of_modEq hb' hz, pow_one]

end Nyll.NeukirchUchida.Rigid
