/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelBoundarySeparation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointAlternatives
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricModulusSupport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelExtension

/-! # Point separation by the original geometric Abel differences -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

variable {K F : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  (M : CurveModel K F) {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))
  [GeometricallyIntegral M.toBase]

local notation "S" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "U" => Over.mk
  (Scheme.Opens.ι (modulusComplement (modulusCurveMap D)) ≫ M.toBase)

/-- The ordinary Jacobian separates points in positive genus.
Two marks give separation in genus zero as well. -/
theorem modulusAbelDifferencePoint_injective
    (hg : 0 < genusFF K F ∨ 2 ≤ (M.functionFieldModulus D).support.card) (b : S ⟶ U) :
    Function.Injective (fun x : S ⟶ U => modulusAbelDifferencePoint M.toBase D x b) := by
  intro x y h
  let a := (M.functionFieldModulus D).classAbel (M.modulusPlace D b)
    (M.functionFieldModulus_modulusPlace_eq_zero D b) (M.modulusPlace_deg_eq_one D b)
  have hx : a (M.modulusPlace D x) = a (M.modulusPlace D y) := by
    apply (M.divisorClassPointEquiv D).injective
    unfold a
    rw [M.divisorClassPointEquiv_abel, M.divisorClassPointEquiv_abel]
    have he : modulusAbelDifferencePoint M.toBase D x b =
        modulusAbelDifferencePoint M.toBase D y b := h
    rw [modulusAbelDifferencePoint_eq_modulusAbelMap,
      modulusAbelDifferencePoint_eq_modulusAbelMap] at he
    exact congrArg Additive.ofMul he
  apply M.modulusPlace_injective D
  rcases hg.symm with hr | hg
  · exact Modulus.eq_of_classAbel_of_two_marks hr (M.modulusPlace D b)
      (M.functionFieldModulus_modulusPlace_eq_zero D b) (M.modulusPlace_deg_eq_one D b)
      (M.functionFieldModulus_modulusPlace_eq_zero D x)
      (M.functionFieldModulus_modulusPlace_eq_zero D y) hx
  apply Pic0.placeDifference_injective_of_genus_pos (M.modulusPlace D b) hg
  have hd := congrArg (M.functionFieldModulus D).toPic0 hx
  unfold a at hd
  rw [Modulus.toPic0_classAbel_of_away _ _ _ _ _ (M.functionFieldModulus_modulusPlace_eq_zero D x),
    Modulus.toPic0_classAbel_of_away _ _ _ _ _ (M.functionFieldModulus_modulusPlace_eq_zero D y)]
    at hd
  exact hd

end AlgebraicCurve.CurveModel

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

local notation "S" => Over.mk (specMap k L)
local notation "O" => Over.mk (j ≫ c)
local notation "i" => tameBoundaryComplementHom c j D hD

/-- Any geometric open point of a hyperbolic curve is determined by
its Abel difference from a fixed geometric open point. -/
theorem geometricAbel_injective
    (hg : 0 < geometricGenus k c ∨
      2 ≤ Nat.card (AnabelianGeometry.FiniteField.GeometricBoundaryPoint k L c j))
    (b : S ⟶ O) :
    Function.Injective (fun x : S ⟶ O => modulusAbelDifferencePoint c D (x ≫ i) (b ≫ i)) := by
  intro x y h
  let cL := baseChange k c L
  let : Algebra L (Limits.pullback c (specMap k L)).functionField :=
    (baseToFunctionField cL).toAlgebra
  have : GeometricallyIntegral (literalCurveModel cL).toBase :=
    inferInstanceAs (GeometricallyIntegral cL)
  obtain ⟨hc, hft⟩ := literalCurveModel_functionField_properties cL
  have hg' := hg.imp
    (fun h => h.trans_le (geometricGenus_eq_genusFF_baseChange k c L).le)
    (fun h => h.trans_eq (card_support_geometricModulus L c j D hD).symm)
  apply (geometricOpenPointEquiv c j D hD L).injective
  apply (literalCurveModel cL).modulusAbelDifferencePoint_injective
    (D.changeBaseOfIdentity (specMap k L)) hg' (geometricOpenPointEquiv c j D hD L b)
  apply (geometricScalarJacobianEquiv c D L).injective
  exact (geometricOpenPointEquiv_abelDifference c j D hD L x b).trans
    (h.trans (geometricOpenPointEquiv_abelDifference c j D hD L y b).symm)

end EtaleFundamentalGroups.Tame
