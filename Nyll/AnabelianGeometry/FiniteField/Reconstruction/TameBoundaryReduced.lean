/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierModulus
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameGeneralizedJacobianKernel
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.JacobianVarieties.Generalized.ModulusCurveIdeal
public import Nyll.SchemeTheory.Divisors.ReducedEtale
public import Nyll.SchemeTheory.Divisors.StalkIdealExt
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.FiniteReducedEtale

/-! # Reducedness of the whole Cartier divisor of the tame boundary -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k : Type u} [Field k] {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j] {d : ℕ}
  (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

include hD

/-- Each nontrivial stalk of the actual modulus ideal is the maximal ideal:
its Cartier multiplicity is positive and bounded by one. -/
theorem tameBoundary_modulusCurveIdeal_isReduced : (modulusCurveIdeal D).IsReduced := by
  let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
  let M := boundaryCurveModel c j
  let I : M.C.IdealSheafData := modulusCurveIdeal D
  have hI : I.IsInvertible := modulusCurveIdeal_isInvertible D
  change I.radical = I
  refine le_antisymm (Scheme.IdealSheafData.le_iff_stalkIdeal_le.mpr ?_) I.le_radical
  intro x
  by_cases hx : x ∈ I.support
  · have hxη : x ≠ genericPoint M.C := by
      intro h
      subst x
      have ht : I.stalkIdeal (genericPoint M.C) = ⊤ :=
        (Ideal.eq_bot_or_top (I.stalkIdeal (genericPoint M.C))).resolve_left
          (hI.stalkIdeal_ne_bot (genericPoint M.C))
      exact (I.stalkIdeal_eq_top_iff (x := genericPoint M.C)).mp ht hx
    let p : closedPoints M.C :=
      ⟨x, AlgebraicCurve.isClosed_singleton_of_ne_genericPoint M.toBase x hxη⟩
    have hle := Inertia.openSourceBoundaryModulus_le_one c j (M.placeEquiv p)
    rw [← hD] at hle
    change M.cartierModulus I hI (M.placeEquiv p) ≤ 1 at hle
    rw [M.cartierModulus_apply, M.placeEquiv.symm_apply_apply] at hle
    have hne : M.cartierMultiplicity I hI p ≠ 0 :=
      fun h => (M.cartierMultiplicity_eq_zero_iff I hI p).mp h hx
    have hone := le_antisymm hle (Nat.pos_of_ne_zero hne)
    have hs := M.stalkIdeal_eq_maximalIdeal_pow I hI p
    rw [hone, pow_one] at hs
    have hproper : I.radical.stalkIdeal x ≠ ⊤ :=
      fun h => (I.radical.stalkIdeal_eq_top_iff (x := x)).mp h hx
    exact (IsLocalRing.le_maximalIdeal hproper).trans hs.ge
  · rw [(I.stalkIdeal_eq_top_iff (x := x)).mpr hx]
    exact le_top

/-- The same reduced structure is carried by the original relative divisor. -/
theorem tameBoundary_isReduced : IsReduced D.I.subscheme := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have hr := tameBoundary_modulusCurveIdeal_isReduced c j D hD
  have h := Scheme.IdealSheafData.IsReduced.comap_of_etale (modulusCurveIdeal D) hr
    (pullback.fst c (𝟙 (Spec (.of k))))
  rw [modulusCurveIdeal_eq_comap, ← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h
  exact Scheme.IdealSheafData.IsReduced.subscheme D.I h

/-- Over a perfect field this is the actual finite étale boundary. -/
theorem tameBoundary_etale [PerfectField k] : Etale (modulusBaseMap D) := by
  have : IsFinite (modulusBaseMap D) := D.isFinite
  have : IsReduced D.I.subscheme := tameBoundary_isReduced c j D hD
  exact Stacks.AlgebraicGeometry.ProperSectionsGeom.etale_of_isFinite_of_isReduced _

end EtaleFundamentalGroups.Tame
