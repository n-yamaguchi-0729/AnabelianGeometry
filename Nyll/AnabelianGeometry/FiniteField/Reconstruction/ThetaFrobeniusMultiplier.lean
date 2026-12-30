/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCoprimePlaceClass
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaRegularTranslate
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaFixedMain
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel

/-! # The auxiliary multiplier for curves over finite fields -/

public section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicCurve.CurveModel

open Divisor Divisor.ThetaCycle

universe u

variable {k K F : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

/-- A single nonzero p-divisible multiplier moves all three regular theta
classes outside theta by the same difference. The curve need not have a
rational point over the initial field of definition. -/
theorem exists_avoidsTheta_multiplier (M : CurveModel K F) {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (e : M.C ≅ pullback c (specMap k K))
    (he : e.hom ≫ pullback.snd c (specMap k K) = M.toBase)
    {p : ℕ} (hp : p.Prime) (R : Place K F) {X : Fin 3 → Divisor K F}
    (hx : ∀ j, IsThetaStar (X j)) :
    ∃ m : ℕ, m ≠ 0 ∧ p ∣ m ∧ AvoidsTheta m X := by
  let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let M₀ : CurveModel k C.functionField := literalCurveModel c
  have : GeometricallyIntegral M₀.toBase := by
    change GeometricallyIntegral c
    infer_instance
  obtain ⟨S, hs, hh⟩ := exists_finite_regular_exceptions R hx
  obtain ⟨P, Q, m, hne, hP, hQ, hm, hp', hclass⟩ :=
    M₀.exists_place_multiplier M e he hp R hs
  refine ⟨m, hm, hp', fun j => ⟨P, Q, ?_⟩⟩
  have hprincipal : IsPrincipal (X j + m • (pt[P] - pt[Q]) - (X j + (pt[P] - pt[Q]))) := by
    rw [add_sub_add_left_eq_sub]
    apply mem_principal.mp
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact (map_sub cl _ _).trans (sub_eq_zero.mpr ((map_nsmul cl m _).trans hclass))
  intro h
  have hpos := h.2
  rw [ell_eq_of_isPrincipal_sub hprincipal, hh P Q hne hP hQ j] at hpos
  exact lt_irrefl _ hpos

end AlgebraicCurve.CurveModel
