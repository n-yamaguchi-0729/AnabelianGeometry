/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicRootCoordinate
public import Nyll.AnabelianGeometry.WeightFiltration.SharedKummerArithmeticLabel
public import Nyll.AlgebraicCurves.FunctionFields.Constants.RatFuncConstantExtensionOrders

/-! # One ambient field for the original coordinate and its cyclic root -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- View the original base coordinate in the same field as the cyclic root,
using the actual power substitution on rational functions. -/
@[instance_reducible]
def ratFuncCyclicBaseAmbientAlgebra
    (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω]
    (m : ℕ) (hm : 0 < m) : Algebra (RatFunc κ) Ω :=
  ((algebraMap (RatFunc κ) Ω).comp (ratFuncPowerHom κ m hm).toRingHom).toAlgebra

/-- The common cover field remains an algebraic closure over the original
base coordinate, since the actual power substitution is integral. -/
theorem ratFuncCyclicBaseAmbient_isAlgClosure
    (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω]
    [IsAlgClosure (RatFunc κ) Ω] (m : ℕ) (hm : 0 < m) :
    let : Algebra (RatFunc κ) Ω := ratFuncCyclicBaseAmbientAlgebra κ Ω m hm
    IsAlgClosure (RatFunc κ) Ω := by
  let f := algebraMap (RatFunc κ) Ω
  let power := (ratFuncPowerHom κ m hm).toRingHom
  have hclosed : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc κ)
  have hf : f.IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have h : (f.comp power).IsIntegral :=
    RingHom.IsIntegral.trans power f (ratFuncPowerHom_isIntegral κ m hm) hf
  intro baseAmbient
  have hint : (algebraMap (RatFunc κ) Ω).IsIntegral := h
  exact ⟨hclosed, Algebra.isAlgebraic_iff_isIntegral.mpr (algebraMap_isIntegral_iff.mp hint)⟩

/-- The genuine base coordinate has its literal root in the same ambient
field as the cover coordinate. -/
theorem ratFuncCyclicBaseAmbient_X
    (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω]
    (m : ℕ) (hm : 0 < m) :
    let root := algebraMap (RatFunc κ) Ω RatFunc.X
    let : Algebra (RatFunc κ) Ω := ratFuncCyclicBaseAmbientAlgebra κ Ω m hm
    algebraMap (RatFunc κ) Ω RatFunc.X = root ^ m := by
  let f := algebraMap (RatFunc κ) Ω
  intro root baseAmbient
  change f (ratFuncPowerHom κ m hm RatFunc.X) = (f RatFunc.X) ^ m
  rw [ratFuncPowerHom_X, map_pow]

/-- Changing from the cover coordinate to its power preserves the literal
embedding of every constant. -/
theorem ratFuncCyclicBaseAmbient_constants
    (κ Ω : Type) [Field κ] [Field Ω] [Algebra (RatFunc κ) Ω]
    (m : ℕ) (hm : 0 < m) :
    let c := (algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ))
    let : Algebra (RatFunc κ) Ω := ratFuncCyclicBaseAmbientAlgebra κ Ω m hm
    (algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ)) = c := by
  let f := algebraMap (RatFunc κ) Ω
  intro c baseAmbient
  apply RingHom.ext
  intro a
  change f (ratFuncPowerHom κ m hm (algebraMap κ (RatFunc κ) a)) =
    f (algebraMap κ (RatFunc κ) a)
  rw [AlgHom.commutes]

/-- The same ambient field can be installed directly at a normalized base
chart, while its cyclic cover chart uses the original rational embedding. -/
@[instance_reducible]
def rationalConfigurationCyclicBaseAmbientAlgebra
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m) :
    Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
  let : Algebra (RatFunc κ) Ω := ratFuncCyclicBaseAmbientAlgebra κ Ω m hm
  rationalConfigurationSharedAmbientAlgebra k κ s Ω

/-- The normalized base chart and the root chart use the same separably
closed point field, with the original base function field as an algebraic
subfield via the power embedding. -/
theorem rationalConfigurationCyclicBaseAmbient_isAlgClosure
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ]
    [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m) :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
    IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω := by
  have baseClosed := ratFuncCyclicBaseAmbient_isAlgClosure κ Ω m hm
  let : Algebra (RatFunc κ) Ω := ratFuncCyclicBaseAmbientAlgebra κ Ω m hm
  let : IsAlgClosure (RatFunc κ) Ω := baseClosed
  exact rationalConfigurationSharedAmbient_isAlgClosure k κ s Ω

/-- The declaration of the normalized base point retains the intended
rational map into the common ambient field on every function. -/
theorem rationalConfigurationCyclicBaseAmbient_map
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m) :
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
    rationalConfigurationGeometricAmbientMap k κ s Ω =
      (algebraMap (RatFunc κ) Ω).comp (ratFuncPowerHom κ m hm).toRingHom := by
  let : Algebra (RatFunc κ) Ω := ratFuncCyclicBaseAmbientAlgebra κ Ω m hm
  exact rationalConfigurationSharedAmbient_map k κ s Ω

/-- The original arithmetic base coordinate is the same power of the root in
the common ambient field, before passing to the geometric cover. -/
theorem rationalConfigurationCyclicBaseAmbient_arithmetic_X
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m) :
    let root := algebraMap (RatFunc κ) Ω RatFunc.X
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    algebraMap (RatFunc k) Ω RatFunc.X = root ^ m := by
  let f := algebraMap (RatFunc κ) Ω
  intro root baseAmbient arithmeticAmbient
  change rationalConfigurationGeometricAmbientMap k κ s Ω
    (algebraMap (RatFunc k) (RatFunc κ) RatFunc.X) = root ^ m
  rw [rationalConfigurationCyclicBaseAmbient_map, ratFunc_constantExtension_map_X]
  change f (ratFuncPowerHom κ m hm RatFunc.X) = (f RatFunc.X) ^ m
  rw [ratFuncPowerHom_X, map_pow]

/-- The common root and the normalized base point use the same literal
coefficient field embedding. -/
theorem rationalConfigurationCyclicBaseAmbient_constants
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ] [Algebra (RatFunc κ) Ω]
    (s : Finset (Projectivization k (k × k))) (m : ℕ) (hm : 0 < m) :
    let c := (algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ))
    let : Algebra (originalFieldGeometricScheme k κ s).functionField Ω :=
      rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s m hm
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    algebraMap κ Ω = c := by
  intro c baseAmbient coefficients
  change (rationalConfigurationGeometricAmbientMap k κ s Ω).comp (algebraMap κ (RatFunc κ)) = c
  rw [rationalConfigurationCyclicBaseAmbient_map]
  exact ratFuncCyclicBaseAmbient_constants κ Ω m hm

end AnabelianGeometry.KummerTheory
