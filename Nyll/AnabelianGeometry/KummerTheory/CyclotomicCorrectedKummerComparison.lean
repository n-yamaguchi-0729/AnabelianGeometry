/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerFiniteComparison
public import Nyll.AnabelianGeometry.KummerTheory.KummerRecovery
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! # The fixed cyclotomic correction at the adic and deck levels -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
  [CharZero Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime]

omit [CharZero K] in
/-- The finite product exponent is the reduction of one corrected adic scalar. -/
theorem finitePowerClass_pow_padic_reduction_mul (a : Kˣ) (r : ℕ) (v u : ℤ_[p]) :
    finitePowerClass (p ^ r) a ^
      ((PadicInt.toZModPow r v).val * (PadicInt.toZModPow r u).val) =
    finitePowerClass (p ^ r) a ^ (PadicInt.toZModPow r (v * u)).val := by
  rw [← zpow_natCast, ← zpow_natCast]
  apply finitePowerClass_zpow_eq_of_zmod_eq
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, map_mul]

omit [CharZero Ω] [IsAlgClosed Ω] in
/-- Compare the original continuous Kummer classes using one fixed change of
arithmetic labels at all finite levels. -/
theorem adicKummerClass_eq_smul_of_cyclotomicCorrected_finitePowerClasses
    (α : Gal(Ω/K)) (u : ℤ_[p]) (a b : Kˣ)
    (h : ∀ r : ℕ, finitePowerClass (p ^ r) a = finitePowerClass (p ^ r) b ^
      ((PadicInt.toZModPow r (cyclotomicCharacter Ω p α.toRingEquiv).val).val *
        (PadicInt.toZModPow r u).val)) :
    adicKummerClass p K a =
      ((cyclotomicCharacter Ω p α.toRingEquiv).val * u) • adicKummerClass p K b := by
  apply adicKummerClass_eq_smul_of_finitePowerClasses
  intro r
  exact (h r).trans (finitePowerClass_pow_padic_reduction_mul b r _ _)

omit [CharZero K] in
/-- A cyclotomic correction has trivial reduction at the deck level once
the selected field contains the deck roots. -/
theorem cyclotomicCharacter_reduction_eq_one_of_primitiveRoot
    (α : Gal(Ω/K)) (n : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    PadicInt.toZModPow n (cyclotomicCharacter Ω p α.toRingEquiv).val = 1 := by
  let w := (PadicInt.toZModPow n (cyclotomicCharacter Ω p α.toRingEquiv).val)
  have hw : ζ ^ w.val = ζ ^ (1 : ℕ) := by
    apply (algebraMap K Ω).injective
    rw [map_pow, map_pow, pow_one]
    have h := cyclotomicCharacter.spec p α.toRingEquiv (algebraMap K Ω ζ)
      (by rw [← map_pow, hζ.pow_eq_one, map_one])
    exact h.symm.trans (α.commutes ζ)
  have hd : w.val ≡ 1 [MOD p ^ n] := by
    have hp : p.Prime := Fact.out
    exact (congrArg (fun m => w.val ≡ 1 [MOD m]) hζ.eq_orderOf).mpr
      ((hζ.isOfFinOrder (pow_ne_zero n hp.ne_zero)).pow_eq_pow_iff_modEq.mp hw)
  apply Eq.trans (ZMod.natCast_zmod_val w).symm
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd

/-- Cyclotomic relabelling retains the deck power and reduces the finite
complement classes to the coordinate recovery theorem. -/
theorem coordinate_recovery_of_cyclotomicCorrected_finitePowerClasses
    (hfg : Field.FG K) (α : Gal(Ω/K)) (u : ℤ_[p])
    (n : ℕ) (hm : 2 < p ^ n) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (E : Set K) (hE : ∀ z : K, z ^ (p ^ n) = 1 → z ∈ E)
    (f : K → K) (hf : Set.InjOn f E)
    (hroot : ∀ z : K, z ^ (p ^ n) = 1 → f z = z ^ (PadicInt.toZModPow n u).val)
    (hclass : ∀ (a : K) (_ : a ∈ E) (z : K) (_ : z ^ (p ^ n) = 1)
      (haz : a ≠ z) (hz0 : z ≠ 0) (hfz0 : f z ≠ 0) (hfaz : f a ≠ f z) (r : ℕ),
      finitePowerClass (p ^ r) (affineComplementUnit (f a) (f z) hfz0 hfaz) =
        finitePowerClass (p ^ r) (affineComplementUnit a z hz0 haz) ^
          ((PadicInt.toZModPow r (cyclotomicCharacter Ω p α.toRingEquiv).val).val *
            (PadicInt.toZModPow r u).val)) :
    (cyclotomicCharacter Ω p α.toRingEquiv).val * u = 1 ∧ ∀ a ∈ E, f a = a := by
  let v := (cyclotomicCharacter Ω p α.toRingEquiv).val
  refine coordinate_recovery_of_finitePowerClasses hfg n hm hζ E hE f hf (v * u) ?_ ?_
  · intro z hz
    rw [hroot z hz, map_mul, cyclotomicCharacter_reduction_eq_one_of_primitiveRoot α n hζ,
      one_mul]
  · intro a ha z hz haz hz0 hfz0 hfaz r
    rw [zpow_natCast]
    exact (hclass a ha z hz haz hz0 hfz0 hfaz r).trans
      (finitePowerClass_pow_padic_reduction_mul _ r v u)

end AnabelianGeometry.KummerTheory
