/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.HomAlgHom
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyIsogenyFunctionFields

/-! # Finite maps of the smooth proper discriminant −20 curve models -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry CategoryTheory WeierstrassCurve.Affine

namespace AnabelianGeometry.PuncturedElliptic

universe v

private theorem exists_curveModel_hom_of_positive_finrank
    {K F E : Type v} [Field K] [CharZero K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (N : CurveModel K F) (M : CurveModel K E) (f : F →ₐ[K] E) (d : ℕ)
    (hd₀ : d ≠ 0) (hd : finrankAlong K f = d) :
    ∃ π : M.C ⟶ N.C, π ≫ N.toBase = M.toBase ∧
      IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      (∀ z : N.C, π.finrank z = d) ∧
      M.C.fromSpecStalk (genericPoint M.C) ≫ π =
        Spec.map (CommRingCat.ofHom
          (M.ffEquiv.toRingHom.comp (f.toRingHom.comp N.ffEquiv.symm.toRingHom))) ≫
          N.C.fromSpecStalk (genericPoint N.C) := by
  let : Algebra F E := algebraAlong f
  let : Module.Finite F E := Module.finite_of_finrank_pos
    (by change 0 < finrankAlong K f; rw [hd]; exact Nat.pos_of_ne_zero hd₀)
  have hIntegral : f.toRingHom.IsIntegral := fun z => IsIntegral.of_finite F z
  obtain ⟨π, hBase, hFinite, hFlat, hPresentation, hDegree, hGeneric, _, _⟩ :=
    N.exists_hom_of_algHom M f hIntegral (inferInstanceAs (Module.Finite F E))
  exact ⟨π, hBase, hFinite, hFlat, hPresentation, fun z => (hDegree z).trans hd, hGeneric⟩

variable {K : Type v} [Field K] [CharZero K] {b : K}

/-- The two-isogeny formulas induce a finite flat degree-two map of any smooth
proper models of the two literal Weierstrass function fields. -/
theorem exists_discriminantMinusTwentyTwoModelMap
    (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0) :
    let W := (discriminantMinusTwentySource b).toAffine
    let V := (discriminantMinusTwentyTarget b).toAffine
    letI := W.functionFieldAlgebra
    letI := V.functionFieldAlgebra
    let β := algebraMap K W.FunctionField b
    ∀ (M : CurveModel K W.FunctionField) (N : CurveModel K V.FunctionField),
    ∃ (f : V.FunctionField →ₐ[K] W.FunctionField) (π : M.C ⟶ N.C),
      f V.functionFieldX = discriminantMinusTwentyTwoX β W.functionFieldX ∧
      f V.functionFieldY = discriminantMinusTwentyTwoY β W.functionFieldX W.functionFieldY ∧
      finrankAlong K f = 2 ∧
      π ≫ N.toBase = M.toBase ∧ IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      (∀ z : N.C, π.finrank z = 2) ∧
      M.C.fromSpecStalk (genericPoint M.C) ≫ π =
        Spec.map (CommRingCat.ofHom
          (M.ffEquiv.toRingHom.comp (f.toRingHom.comp N.ffEquiv.symm.toRingHom))) ≫
          N.C.fromSpecStalk (genericPoint N.C) := by
  intro W V
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  let : Algebra K V.FunctionField := V.functionFieldAlgebra
  intro β M N
  obtain ⟨f, hX, hY, hRank⟩ := exists_discriminantMinusTwentyTwoFunctionFieldMap hb
  obtain ⟨π, hBase, hFinite, hFlat, hPresentation, hDegree, hGeneric⟩ :=
    exists_curveModel_hom_of_positive_finrank N M f 2 (by decide) hRank
  exact ⟨f, π, hX, hY, hRank, hBase, hFinite, hFlat, hPresentation, hDegree, hGeneric⟩

/-- The three-isogeny formulas induce a finite flat degree-three map of the
same pair of smooth proper models. -/
theorem exists_discriminantMinusTwentyThreeModelMap
    (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0)
    {u : K} (hu : u ^ 2 = discriminantMinusTwentyScale b) :
    let W := (discriminantMinusTwentySource b).toAffine
    let V := (discriminantMinusTwentyTarget b).toAffine
    letI := W.functionFieldAlgebra
    letI := V.functionFieldAlgebra
    let β := algebraMap K W.FunctionField b
    let υ := algebraMap K W.FunctionField u
    ∀ (M : CurveModel K W.FunctionField) (N : CurveModel K V.FunctionField),
    ∃ (f : V.FunctionField →ₐ[K] W.FunctionField) (π : M.C ⟶ N.C),
      f V.functionFieldX = discriminantMinusTwentyThreeX β W.functionFieldX ∧
      f V.functionFieldY = discriminantMinusTwentyThreeY β υ W.functionFieldX W.functionFieldY ∧
      finrankAlong K f = 3 ∧
      π ≫ N.toBase = M.toBase ∧ IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧
      (∀ z : N.C, π.finrank z = 3) ∧
      M.C.fromSpecStalk (genericPoint M.C) ≫ π =
        Spec.map (CommRingCat.ofHom
          (M.ffEquiv.toRingHom.comp (f.toRingHom.comp N.ffEquiv.symm.toRingHom))) ≫
          N.C.fromSpecStalk (genericPoint N.C) := by
  intro W V
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  let : Algebra K V.FunctionField := V.functionFieldAlgebra
  intro β υ M N
  obtain ⟨f, hX, hY, hRank⟩ := exists_discriminantMinusTwentyThreeFunctionFieldMap hb hu
  obtain ⟨π, hBase, hFinite, hFlat, hPresentation, hDegree, hGeneric⟩ :=
    exists_curveModel_hom_of_positive_finrank N M f 3 (by decide) hRank
  exact ⟨f, π, hX, hY, hRank, hBase, hFinite, hFlat, hPresentation, hDegree, hGeneric⟩

end AnabelianGeometry.PuncturedElliptic
