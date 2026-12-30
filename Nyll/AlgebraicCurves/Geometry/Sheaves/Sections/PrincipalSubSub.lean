/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRationalTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRationalIsomorphism
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.EqMulEqAddOrdPresentations
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealDivisorRangeModuleEqLSpaceOn

/-! # The rational function measuring the tensor discrepancy -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Modules

theorem frameCorrection
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x] {L : X.Modules}
    (hL : Scheme.Modules.IsInvertible L)
    (D : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Divisor K X.functionField)
    (φ : ∀ U : X.Opens, Γ(L, U) →+ (X.functionField : Type u))
    (hnat : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(L, U), φ V ((L).presheaf.map (homOfLE h).op m) = φ U m)
    (hsmul : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(L, U)),
      φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m)
    (hinj : ∀ U : X.Opens, Nonempty U → Function.Injective (φ U))
    (hrange : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
            X.functionField))
    : let _ := (baseToFunctionField x).toAlgebra
      ∃ c : X.functionFieldˣ, ∀ (U : X.Opens) [Nonempty U] (s : Γ(L, U)) (hs : IsFrameOn s U)
        (v : Place K X.functionField), v ∈ placesOf x U →
        D v + v.ord (c : X.functionField) + v.ord (hL.frameRationalUnit U s hs : X.functionField) =
          0 := by
  intro alg
  obtain ⟨E, ψ, nat, smul, inj, range, value⟩ := hL.exists_divisor_range_eq_lSpaceOn x L
  obtain ⟨a, coordinate⟩ := hL.exists_unit_functionFieldHom_eq_mul ψ nat smul inj
  obtain ⟨V, t, mem, frame⟩ := hL.exists_frameSection (genericPoint X)
  have : Nonempty V := ⟨⟨_, mem⟩⟩
  obtain ⟨b, nb, _, orders, _⟩ :=
    exists_eq_mul_and_eq_add_ord_of_presentations x L E D ψ φ nat hnat smul hsmul inj hinj
      range hrange ⟨V, t, frameSection_ne_zero frame⟩
  refine ⟨Units.mk0 b nb * a, ?_⟩
  rintro U ne s hs v ⟨y, hy, closed, hv⟩
  have raw := value U s y hy closed (IdealSheafData.IsInvertible.frameGenerates hs y) v hv
  let z := hL.frameRationalUnit U s hs
  rw [coordinate] at raw
  change WithZero.exp (E v) = v.adicValuation ((a : X.functionField) * (z : X.functionField)) at raw
  rw [v.adicValuation_eq_exp_neg_ord (mul_ne_zero a.ne_zero z.ne_zero),
    v.ord_mul a.ne_zero z.ne_zero, orders] at raw
  have identity := WithZero.exp_injective raw
  change D v + v.ord (b * (a : X.functionField)) + v.ord (z : X.functionField) = 0
  rw [v.ord_mul nb a.ne_zero]
  omega

theorem isPrincipal_sub_sub_of_presentations_tensor
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x] (L L' : X.Modules)
    (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L')
    (D D' D'' : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Divisor K X.functionField)
    (φ : ∀ U : X.Opens, Γ(L, U) →+ (X.functionField : Type u))
    (hnat : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(L, U), φ V ((L).presheaf.map (homOfLE h).op m) = φ U m)
    (hsmul : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(L, U)),
      φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m)
    (hinj : ∀ U : X.Opens, Nonempty U → Function.Injective (φ U))
    (hrange : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
            X.functionField))
    (φ' : ∀ U : X.Opens, Γ(L', U) →+ (X.functionField : Type u))
    (hnat' : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(L', U), φ' V ((L').presheaf.map (homOfLE h).op m) = φ' U m)
    (hsmul' : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(L', U)),
      φ' U (a • m) = algebraMap Γ(X, U) X.functionField a * φ' U m)
    (hinj' : ∀ U : X.Opens, Nonempty U → Function.Injective (φ' U))
    (hrange' : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ' U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D' : Set
            X.functionField))
    (φ'' : ∀ U : X.Opens, Γ(L ⊗ L', U) →+ (X.functionField : Type u))
    (hnat'' : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(L ⊗ L', U), φ'' V ((L ⊗ L').presheaf.map (homOfLE h).op m) = φ'' U m)
    (hsmul'' : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(L ⊗ L', U)),
      φ'' U (a • m) = algebraMap Γ(X, U) X.functionField a * φ'' U m)
    (hinj'' : ∀ U : X.Opens, Nonempty U → Function.Injective (φ'' U))
    (hrange'' : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ'' U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D'' : Set
            X.functionField)) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    AlgebraicCurve.Divisor.IsPrincipal (D'' - D - D') :=
  by
    intro alg
    obtain ⟨a, A⟩ := frameCorrection x hL D φ hnat hsmul hinj hrange
    obtain ⟨b, B⟩ := frameCorrection x hL' D' φ' hnat' hsmul' hinj' hrange'
    obtain ⟨c, C⟩ := frameCorrection x (hL.tensor hL') D'' φ'' hnat'' hsmul'' hinj'' hrange''
    obtain ⟨r, tensor⟩ := hL.exists_unit_tensorFrameRationalUnit_eq_mul hL'
    refine ⟨((a * b) * (c * r)⁻¹ : X.functionFieldˣ).val, Units.ne_zero _, fun v => ?_⟩
    obtain ⟨y, closed, hv⟩ := exists_closedPoint_range_stalk_eq x v
    obtain ⟨U, s, t, mem, hs, ht⟩ := hL.exists_common_frameSections hL' y
    have : Nonempty U := ⟨⟨_, mem⟩⟩
    have atU : v ∈ placesOf x U := ⟨y, mem, closed, hv⟩
    have left := A U s hs v atU
    have right := B U t ht v atU
    have both := C U (tensorSections s t) (hs.tensorSections ht) v atU
    have productOrder (u w : X.functionFieldˣ) :
        v.ord ((u * w : X.functionFieldˣ) : X.functionField) =
          v.ord (u : X.functionField) + v.ord (w : X.functionField) :=
      v.ord_mul u.ne_zero w.ne_zero
    rw [tensor U s t hs ht, productOrder, productOrder] at both
    rw [sub_apply, sub_apply, productOrder, productOrder,
      Units.val_inv_eq_inv_val, v.ord_inv, productOrder]
    omega

end AlgebraicGeometry.Scheme.Modules
