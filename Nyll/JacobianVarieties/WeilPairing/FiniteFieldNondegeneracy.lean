/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.WeilPairing.PrimeToCharacteristicNondegeneracy
public import Nyll.JacobianVarieties.WeilPairing.TransportedDivisorialPairing

/-!
# Prime-to-characteristic Weil nondegeneracy over finite constants

Over the algebraic closure the exponent is a unit, so the general
nondegeneracy theorem applies before transport to the given torsion group.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace AlgebraicCurve.DivisorialWeilPairingData

/-- The actual divisorial Weil pairing is nondegenerate at every invertible
exponent over an algebraic closure of finite constants. -/
theorem toHom_injective_finiteField
    (k : Type*) [Field k] [Finite k]
    {K F : Type*} [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [Field F] [Algebra K F] [HasPrincipalDivisors K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    {n : ℕ} [NeZero n] (hn : (n : K) ≠ 0)
    (w : DivisorialWeilPairingData K F n) : Function.Injective w.toHom :=
  w.toHom_injective_of_isUnit hfg (isUnit_iff_ne_zero.mpr hn)

/-- Transporting the same pairing preserves prime-to-characteristic
nondegeneracy over finite constants. -/
theorem pairingOn_injective_finiteField
    (k : Type*) [Field k] [Finite k]
    {K F B : Type*} [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [Field F] [Algebra K F] [HasPrincipalDivisors K F] [AddCommGroup B]
    {n : ℕ} [NeZero n] (w : DivisorialWeilPairingData K F n)
    (e : Pic0.torsion K F n ≃+ B)
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hn : (n : K) ≠ 0) : Function.Injective (w.pairingOn e) := by
  intro a b hab
  apply e.symm.injective
  apply w.toHom_injective_finiteField k hfg hn
  apply Additive.toMul.injective
  ext z
  have h := congrArg (fun χ : Additive (AddChar B K) => Additive.toMul χ (e z)) hab
  simpa only [pairingOn_apply, e.symm_apply_apply, toHom_apply_apply] using h

end AlgebraicCurve.DivisorialWeilPairingData
