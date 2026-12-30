/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.SetTheory.Cardinal.Finite
public import Nyll.JacobianVarieties.Autoduality.Cohomology

/-!
# Cardinality of the character group of Picard torsion
-/

public section

namespace AlgebraicCurve.Pic0.torsion

/-- An injection into the character group of Picard torsion is a bijection when the field
contains enough roots of unity. -/
theorem bijective_of_injective {K F : Type*} [Field K] [Field F] [Algebra K F]
    {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n] [Finite (Pic0.torsion K F n)]
    (f : Pic0.torsion K F n →+ Additive (HomPic0Gm K F n)) (hf : Function.Injective f) :
    Function.Bijective f := by
  let T : Type _ := Pic0.torsion K F n
  have hpow (a : Multiplicative T) : a ^ n = 1 := by
    calc
      a ^ n = Multiplicative.ofAdd (n • a.toAdd) :=
        (ofAdd_nsmul n a.toAdd).symm
      _ = 1 := by rw [HomPic0Gm.nsmul_eq_zero, ofAdd_zero]
  have : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative T)) :=
    HasEnoughRootsOfUnity.of_dvd K (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
  let toUnits : HomPic0Gm K F n ≃ (Multiplicative T →* Kˣ) :=
    AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv
  have hcard : Nat.card (Additive (HomPic0Gm K F n)) = Nat.card T :=
    (Nat.card_congr toUnits).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative T) K)
  have : Finite (Additive (HomPic0Gm K F n)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  exact (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard.symm⟩

end AlgebraicCurve.Pic0.torsion
