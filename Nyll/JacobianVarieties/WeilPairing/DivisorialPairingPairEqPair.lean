/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Pic0.TorsionOrdEqMul
public import Nyll.JacobianVarieties.WeilPairing.Divisorial
import Mathlib.Tactic.Ring

/-! # Adjunction between changing the level and multiplying a divisor -/

public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {m n : ℕ}

namespace WeilRepresentative

/-- The same divisor at higher level, witnessed by a power of the original unit. -/
private def raiseLevel (a : WeilRepresentative K F m) (n : ℕ) :
    WeilRepresentative K F (m * n) where
  divisor := a.divisor
  witness := a.witness ^ n
  orders v := by
    rw [Units.val_pow_eq_pow_val, ← zpow_natCast, Place.ord_zpow, a.orders, Nat.cast_mul,
      mul_left_comm, mul_assoc]
  split := a.split

/-- A multiple of a higher-level divisor uses the same function at the lower level. -/
private def scaleDown (a : WeilRepresentative K F (m * n)) :
    WeilRepresentative K F m where
  divisor := (n : ℤ) • a.divisor
  witness := a.witness
  orders v := by
    rw [a.orders, Nat.cast_mul, smul_apply, smul_eq_mul, mul_assoc]
  split v h := a.split v (Divisor.support_smul_subset _ _ h)

end WeilRepresentative

namespace DivisorialWeilPairingData

/-- Moving a factor of the torsion level to the first argument preserves the pairing value. -/
theorem pair_eq_pair_of_coe_eq_nsmul {K F : Type*} [Field K] [Field F] [Algebra K F]
    (m n : ℕ) [NeZero m] [NeZero (m * n)] [HasPrincipalDivisors K F]
    (e_mn : DivisorialWeilPairingData K F (m * n))
    (e_m : DivisorialWeilPairingData K F m)
    (x : Pic0.torsion K F (m * n)) (y : Pic0.torsion K F m)
    (y' : Pic0.torsion K F (m * n)) (hy : (y' : Pic0 K F) = (y : Pic0 K F))
    (x' : Pic0.torsion K F m) (hx : (x' : Pic0 K F) = (n : ℤ) • (x : Pic0 K F)) :
    e_mn.pair x y' = e_m.pair x' y := by
  obtain ⟨d, rfl, rfl⟩ := e_mn.exists_datum x y'
  obtain ⟨g, hg, ord⟩ := Pic0.torsion.exists_forall_ord_eq_mul y d.degZeroRight hy
  let b : WeilRepresentative K F m :=
    ⟨d.D₂, Units.mk0 g hg, ord, d.right.split⟩
  let large : WeilDatum K F (m * n) := ⟨d.left, b.raiseLevel n, d.apart⟩
  let small : WeilDatum K F m := ⟨d.left.scaleDown, b,
    Disjoint.mono_left (Divisor.support_smul_subset _ _) d.apart⟩
  have hleft : x' = small.classLeft := by
    apply Subtype.ext
    exact hx.trans (Pic0.zsmul_mk (n : ℤ) d.degZeroLeft)
  have hright : y = small.classRight := Subtype.ext hy.symm
  rw [hleft, hright, e_m.compatible]
  refine (e_mn.compatible large).trans ?_
  change Divisor.evalFun d.f₁ d.D₂ / Divisor.evalFun (g ^ n) d.D₁ =
    Divisor.evalFun d.f₁ d.D₂ / Divisor.evalFun g ((n : ℤ) • d.D₁)
  rw [← zpow_natCast g, Divisor.evalFun_zpow_left_of_ord_eq_zero hg _
    d.left.split (fun v h => b.regular v (Finset.disjoint_left.mp d.apart h)),
    Divisor.evalFun_zsmul_divisor]

end DivisorialWeilPairingData

end AlgebraicCurve

end
