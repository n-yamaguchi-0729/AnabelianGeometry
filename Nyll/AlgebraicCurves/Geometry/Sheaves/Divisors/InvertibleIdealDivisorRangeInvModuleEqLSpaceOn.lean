/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealDivisorRangeModuleEqLSpaceOn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleComap

/-! # The canonical inverse section in rational coordinates -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory AlgebraicCurve

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible

open AlgebraicGeometry.Scheme.Modules

private theorem equationInFrame {X : Scheme.{u}} {I : X.IdealSheafData} (h : I.IsInvertible)
    (W : X.affineOpens) (s : Γ(I.invModule, W)) (frame : IsFrameOn s W.val) :
    ∃ a : Γ(X, W), I.ideal W = Ideal.span {a} ∧ sectionAt I.invModuleSection W = a • s := by
  obtain ⟨a, eq⟩ := (frameSection_bijective frame).surjective (sectionAt I.invModuleSection W)
  have span := h.isInvertible_invModule.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul
    s frame I.invModuleSection a eq.symm W le_rfl
  rw [h.zeroSchemeIdeal_invModuleSection] at span
  change I.ideal W = Ideal.span {(X.presheaf.map (𝟙 (Opposite.op W.val))).hom a} at span
  rw [X.presheaf.map_id] at span
  exact ⟨a, span, eq.symm⟩

private theorem nonvanishing {X : Scheme.{u}} [IsIntegral X] {I : X.IdealSheafData}
    (h : I.IsInvertible) : sectionAt I.invModuleSection ⊤ ≠ 0 := by
  obtain ⟨W, s, mem, sub, frame⟩ := framedRefinement h.isInvertible_invModule
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty W.val := ⟨⟨_, mem⟩⟩
  obtain ⟨a, eq, coord⟩ := equationInFrame h W s frame
  intro z
  apply nonZeroDivisors.ne_zero (h.generator_regular W a eq)
  apply (frameSection_bijective frame).injective
  change a • s = (0 : Γ(X, W)) • s
  rw [← coord, ← sectionAt_res I.invModuleSection (homOfLE sub), z, map_zero, zero_smul]

theorem exists_divisor_range_invModule_eq_lSpaceOn
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x] [QuasiCompact x] [SmoothOfRelativeDimension 1 x]
    {I : X.IdealSheafData} (hI : I.IsInvertible) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    ∃ (D : AlgebraicCurve.Divisor K X.functionField)
      (φ : ∀ U : X.Opens, Γ(I.invModule, U) →+ (X.functionField : Type u)),
      ((∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
          ∀ m : Γ(I.invModule, U), φ V (I.invModule.presheaf.map (homOfLE h).op m) = φ U m) ∧
      (∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(I.invModule, U)),
          φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m) ∧
      (∀ U : X.Opens, Nonempty U → Function.Injective (φ U)) ∧
      (∀ U : X.Opens, IsAffineOpen U → Nonempty U →
          Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
              X.functionField)) ∧
      (∀ (U : X.Opens) (s : Γ(I.invModule, U)) (y : X), y ∈ U → IsClosed ({y} : Set X) →
          (∀ (W : X.Opens) (h : W ≤ U), y ∈ W → ∀ m : Γ(I.invModule, W), ∃ a : Γ(X, W), m = a •
              I.invModule.presheaf.map (homOfLE h).op s) →
          ∀ v : AlgebraicCurve.Place K X.functionField,
            (algebraMap (X.presheaf.stalk y) X.functionField).range = v.toValuationSubring.toSubring
                →
            WithZero.exp (D v) = v.adicValuation (φ U s))) ∧
      φ ⊤ (I.invModuleSection.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) ≠ 0 ∧
      (∀ (U : X.Opens) (hU : IsAffineOpen U) (g : Γ(X, U)) (y : X) (hyU : y ∈ U), IsClosed ({y} :
          Set X) →
          I.ideal ⟨U, hU⟩ = Ideal.span {g} →
          ∀ v : AlgebraicCurve.Place K X.functionField,
            (algebraMap (X.presheaf.stalk y) X.functionField).range = v.toValuationSubring.toSubring
                →
            let _ : Nonempty U := ⟨⟨y, hyU⟩⟩
            D v + v.ord (φ ⊤ (I.invModuleSection.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1))) =
              v.ord (algebraMap Γ(X, U) X.functionField g)) :=
  by
    intro alg
    have line := hI.isInvertible_invModule
    obtain ⟨D, φ, nat, smul, inj, range, value⟩ :=
      line.exists_divisor_range_eq_lSpaceOn x I.invModule
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    let z := φ ⊤ (sectionAt I.invModuleSection ⊤)
    have nz : z ≠ 0 := fun e => nonvanishing hI
      (inj ⊤ inferInstance (e.trans (map_zero (φ ⊤)).symm))
    refine ⟨D, φ, ⟨nat, smul, inj, range, value⟩, nz, ?_⟩
    intro U aff g y hy closed span v hv
    have : Nonempty U := ⟨⟨y, hy⟩⟩
    obtain ⟨W, s, here, sub, frame⟩ := framedRefinement line hy
    have : Nonempty W.val := ⟨⟨_, here⟩⟩
    obtain ⟨a, eq, coord⟩ := equationInFrame hI W s frame
    have compare := generatorValue x I ⟨U, aff⟩ W sub g a span eq v ⟨y, here, closed, hv⟩
    have localValue := value W s y here closed (frameGenerates frame y) v hv
    have factor : z = algebraMap Γ(X, W) X.functionField a * φ W s := by
      unfold z
      rw [← nat ⊤ W le_top inferInstance, sectionAt_res, coord, smul]
    have identity : v.adicValuation z =
        v.adicValuation (algebraMap Γ(X, U) X.functionField g) * WithZero.exp (D v) := by
      rw [factor, Valuation.map_mul, compare, localValue]
    have ng : algebraMap Γ(X, U) X.functionField g ≠ 0 := by
      intro zero
      rw [zero, map_zero, zero_mul] at identity
      exact (Valuation.ne_zero_iff _).mpr nz identity
    rw [v.adicValuation_eq_exp_neg_ord nz, v.adicValuation_eq_exp_neg_ord ng,
      ← WithZero.exp_add] at identity
    have orders := WithZero.exp_injective identity
    change D v + v.ord z = v.ord (algebraMap Γ(X, U) X.functionField g)
    omega

end AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible
