/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.AdicPullback
public import Nyll.EtaleCohomology.Classical.RationalAdic
public import Nyll.EtaleCohomology.Frobenius.ArithmeticComparison
public import Nyll.SchemeTheory.Morphisms.FiniteFieldConstantAction
public import Nyll.SchemeTheory.Morphisms.FrobeniusBaseChange
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Frobenius on classical rational ℓ-adic cohomology

The original base-changed q-power scheme Frobenius acts on the original
integral compatible families and their original rational scalar extensions.
The geometric/arithmetic site comparison gives
the equality with inverse arithmetic Frobenius on these same objects.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace EtaleCohomology

open EtaleCohomology.Classical

variable (k Ω : Type u) [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "XΩ" => pullback (X ↘ Spec (CommRingCat.of k))
  (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))

/-- Actual scheme Frobenius acts on the existing integral classical
ℓ-adic cohomology. -/
def finiteFieldFrobeniusEllAdicCohomology (i : ℕ) :
    Module.End ℤ_[ℓ] (ellAdicCohomology XΩ ℓ i) :=
  ellAdicCohomologyPullback ℓ (Scheme.constantBaseChangeFrobenius k Ω X) i

/-- Actual scheme Frobenius acts on the standard classical rational
ℓ-adic cohomology, by scalar extension of the original integral action. -/
def finiteFieldFrobeniusRationalEllAdicCohomology (i : ℕ) :
    Module.End ℚ_[ℓ] (rationalEllAdicCohomology ℓ XΩ i) :=
  rationalEllAdicCohomologyPullback ℓ (Scheme.constantBaseChangeFrobenius k Ω X) i

/-- The geometric/arithmetic equality at actual finite coefficients
passes to the same integral inverse limit. -/
theorem finiteFieldFrobeniusEllAdicCohomology_eq_inverseArithmetic (i : ℕ) :
    finiteFieldFrobeniusEllAdicCohomology k Ω X ℓ i =
      ellAdicCohomologyPullback ℓ (Scheme.constantFieldTwist k Ω X
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω).symm) i := by
  apply LinearMap.ext
  intro a
  apply ellAdicCohomology_ext XΩ ℓ i
  intro n
  exact geometricFrobenius_eq_inverseArithmetic_on_constantCohomology k Ω X
    (ellPowerCoefficients ℓ n) i (a.val n)

/-- Scalar extension retains the actual inverse-arithmetic comparison. -/
theorem finiteFieldFrobeniusRationalEllAdicCohomology_eq_inverseArithmetic (i : ℕ) :
    finiteFieldFrobeniusRationalEllAdicCohomology k Ω X ℓ i =
      rationalEllAdicCohomologyPullback ℓ (Scheme.constantFieldTwist k Ω X
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω).symm) i :=
  congrArg (fun t : Module.End ℤ_[ℓ] (ellAdicCohomology XΩ ℓ i) =>
    t.baseChange ℚ_[ℓ])
      (finiteFieldFrobeniusEllAdicCohomology_eq_inverseArithmetic k Ω X ℓ i)

end EtaleCohomology
