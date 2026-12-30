/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.AdicKummerClass

/-!
# Arithmetic separation for the actual continuous adic Kummer class

Finite power-class separation applies to the original continuous H¹ class. In particular its
scalar stabilizer on a nontorsion unit is trivial.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K]

/-- A nontorsion unit's actual continuous adic Kummer class has trivial scalar stabilizer. -/
theorem adicKummerClass_smul_fixed_iff
    (hfg : Field.FG K) (a : Kˣ) (ha : ¬ IsOfFinOrder a) (u : ℤ_[p]) :
    u • adicKummerClass p K a = adicKummerClass p K a ↔ u = 1 := by
  constructor
  · intro h
    apply padic_eq_one_of_forall_finitePowerClass_eq_zpow hfg a ha u
      (fun n => ((PadicInt.toZModPow n u).val : ℤ))
    · intro n
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · intro n
      exact finitePowerClass_of_adicKummerClass_eq_smul p K a a u h.symm n
  · rintro rfl
    exact one_smul _ _

/-- The original adic Kummer class of a nontorsion unit has no nonzero
p-adic annihilator. -/
theorem adicKummerClass_smul_eq_zero_iff
    (hfg : Field.FG K) (a : Kˣ) (ha : ¬ IsOfFinOrder a) (u : ℤ_[p]) :
    u • adicKummerClass p K a = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hfixed : (u + 1) • adicKummerClass p K a = adicKummerClass p K a := by
      rw [add_smul, h, one_smul, zero_add]
    have hu := (adicKummerClass_smul_fixed_iff p K hfg a ha (u + 1)).mp hfixed
    exact add_eq_right.mp hu
  · rintro rfl
    exact zero_smul _ _

/-- Equality of the actual continuous adic classes forces the quotient to be a
root of unity of order prime to the selected prime. -/
theorem primeToOrder_div_of_adicKummerClass_eq
    (hfg : Field.FG K) (a b : Kˣ)
    (h : adicKummerClass p K a = adicKummerClass p K b) :
    IsOfFinOrder (a / b) ∧ p.Coprime (orderOf (a / b)) := by
  apply primeToOrder_div_of_forall_finitePowerClass_eq hfg a b
  intro n
  have hs : adicKummerClass p K a = (1 : ℤ_[p]) • adicKummerClass p K b := by
    rw [one_smul]
    exact h
  have H := finitePowerClass_of_adicKummerClass_eq_smul p K b a 1 hs n
  refine H.trans ?_
  have he : ((((PadicInt.toZModPow n) (1 : ℤ_[p])).val : ℤ) : ZMod (p ^ n)) =
      (1 : ℤ) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, map_one, Int.cast_one]
  exact (finitePowerClass_zpow_eq_of_zmod_eq _ _ he).trans (zpow_one _)

end AnabelianGeometry.KummerTheory
