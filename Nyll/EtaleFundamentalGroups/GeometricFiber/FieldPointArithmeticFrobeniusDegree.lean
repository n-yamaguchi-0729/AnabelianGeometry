/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.ArithmeticConstantScaling

/-!
# Arithmetic Frobenius degree of the actual field-point map

The arithmetic Frobenius of a finite field-valued point has its actual
extension degree in the original arithmetic marking. The point morphism
and the specified geometric fibre comparison are unchanged. The literal
restriction formula is supplied by `FieldPointArithmeticSection`, and the
existing finite-base scaling theorem computes its degree.

This degree statement does not supply membership in a specified
normalization decomposition image or an identification with a local Artin
value. When the field of definition is larger than the closed point's
residue field, its arithmetic Frobenius is the corresponding power.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LocalClassFieldTheory ClassFormation

namespace AlgebraicGeometry.FiniteEtale

/-- Arithmetic Frobenius of the specified field-valued point has its
actual extension degree in the original base-field marking. -/
theorem repointedFieldPointGaloisHom_frobenius_degree
    (k E κ : Type u) [Field k] [Fintype k] [Field E] [Fintype E] [Field κ]
    [Algebra k E] [FiniteDimensional k E] [Algebra k κ] [Algebra E κ]
    [IsScalarTower k E κ] [IsSepClosure k κ] [IsSepClosure E κ]
    [IsSepClosed κ] [IsAlgClosed κ]
    {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (x : Spec (.of E) ⟶ X)
    (hx : x ≫ f = ξ k E)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (t : fiber (ξ E κ ≫ x) ≅ fiber y) :
    residueAbsoluteDegreeIn k κ
      (arithmeticFundamentalGroupHom k κ f y
        (repointedFieldPointGaloisHom E κ x y t
          (FiniteField.frobeniusAlgEquivOfAlgebraic E κ))) =
      Multiplicative.ofAdd (Module.finrank k E : ZHat) := by
  rw [repointedFieldPointGaloisHom_arithmetic k E κ f x hx y t]
  rw [residueAbsoluteDegreeIn_restrictScalars_tower k E κ,
    residueAbsoluteDegreeIn_frobenius]
  simp only [toAdd_ofAdd, nsmul_eq_mul, mul_one]

end AlgebraicGeometry.FiniteEtale
