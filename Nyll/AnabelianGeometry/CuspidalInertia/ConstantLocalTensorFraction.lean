/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Function-field coefficients of the original stalk tensor -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct nonZeroDivisors

namespace AnabelianGeometry.CuspidalInertia

universe u

/-- The tensor of an original stalk with extended constants is a domain
when the original curve is geometrically integral. -/
theorem constantTensor_stalk_isDomain
    {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    (y : C) :
    let A := C.presheaf.stalk y
    let : Algebra k A := NeronModelInfra.stalkAlgebra c y
    IsDomain (A ⊗[k] κ) := by
  intro A kA
  let : Algebra k C.functionField := c.functionFieldAlgebra
  have hcoeff (a : k) : algebraMap k C.functionField a =
      algebraMap A C.functionField (algebraMap k A a) :=
    AlgebraicCurve.baseToFunctionField_apply_eq_algebraMap_stalk c y a
  have : IsScalarTower k A C.functionField := IsScalarTower.of_algebraMap_eq hcoeff
  let : GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k C.functionField))) :=
    GeometricallyIntegral.spec_functionField c
  let f := Spec.map (CommRingCat.ofHom (algebraMap k C.functionField))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  let : IsIntegral (pullback f g) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  let : IsIntegral (Spec (.of (C.functionField ⊗[k] κ))) :=
    IsIntegral.of_isIso (pullbackSpecIso k C.functionField κ).hom
  have : IsDomain (C.functionField ⊗[k] κ) :=
    (affine_isIntegral_iff (.of (C.functionField ⊗[k] κ))).mp inferInstance
  let a := IsScalarTower.toAlgHom k A C.functionField
  let m := Algebra.TensorProduct.map a (AlgHom.id k κ)
  have hm : Function.Injective m :=
    TensorProduct.map_injective_of_flat_flat a.toLinearMap (LinearMap.id : κ →ₗ[k] κ)
      (IsFractionRing.injective A C.functionField) fun _ _ h => h
  exact hm.isDomain m.toRingHom

/-- The ambient field of the cusp's valuation ring is also the fraction
field of the original stalk tensor before its prime localization. -/
theorem isFractionRing_of_localized_constantTensor
    {B R L : Type u} [CommRing B] [IsDomain B] [CommRing R] [IsDomain R] [Field L]
    [Algebra B R] [Algebra R L] [Algebra B L] [IsScalarTower B R L] [IsFractionRing R L]
    (P : Ideal B) [P.IsPrime] [IsLocalization.AtPrime R P] : IsFractionRing B L := by
  have hf : Function.Injective (algebraMap B R) :=
    IsLocalization.injective R P.primeCompl_le_nonZeroDivisors
  have hloc : IsLocalization ((nonZeroDivisors R).comap (algebraMap B R)) L :=
    IsLocalization.localization_localization_isLocalization_of_has_all_units
      P.primeCompl (nonZeroDivisors R) L (fun _ hx => hx.mem_nonZeroDivisors)
  have hc : (nonZeroDivisors R).comap (algebraMap B R) = nonZeroDivisors B := by
    ext a
    change algebraMap B R a ∈ nonZeroDivisors R ↔ a ∈ nonZeroDivisors B
    rw [mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _ hf]
  change IsLocalization (nonZeroDivisors B) L
  rw [← hc]
  exact hloc

end AnabelianGeometry.CuspidalInertia
