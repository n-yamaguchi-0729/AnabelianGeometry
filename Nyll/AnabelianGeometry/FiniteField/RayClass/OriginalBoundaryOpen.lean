/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameBoundaryJacobianAbel

/-! # The original open curve as the complement of its Cartier boundary -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.GeneralizedJacobian

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  Inertia.smoothOpenCurve CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k : Type u} [Field k] {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))

/-- The open complement of the entire Cartier boundary is the original dense open. -/
theorem tameBoundaryComplement_range
    (hD : let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j) :
    Set.range (modulusComplement (modulusCurveMap D)).ι = Set.range j := by
  let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
  let M := boundaryCurveModel c j
  let I := modulusCurveIdeal D
  let hI := modulusCurveIdeal_isInvertible D
  ext x
  rw [Scheme.Opens.range_ι]
  change x ∉ I.support ↔ x ∈ Set.range j
  by_cases hη : x = genericPoint C
  · subst x
    have htop : I.stalkIdeal (genericPoint C) = ⊤ :=
      (Ideal.eq_bot_or_top (I.stalkIdeal (genericPoint C))).resolve_left
        (hI.stalkIdeal_ne_bot (genericPoint C))
    have hi := (I.stalkIdeal_eq_top_iff (x := genericPoint C)).mp htop
    have hj : genericPoint C ∈ Set.range j :=
      ((genericPoint_spec C).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
        (by rw [Set.univ_inter]; exact Set.range_nonempty j)
    exact iff_of_true hi hj
  · let x' : closedPoints C := ⟨x, AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x hη⟩
    let v := Inertia.openSourcePlaceEquiv c j x'
    have hv : M.placeEquiv.symm v = x' := by
      rw [boundaryCurveModel_placeEquiv_eq]
      exact Equiv.symm_apply_apply _ _
    have hx :
        (boundaryCurveModel c j).functionFieldModulus D v = 0 ↔ x ∉ I.support := by
      have h := M.cartierModulus_eq_zero_iff I hI v
      rw [hv] at h
      exact h
    rw [← hx, hD]
    exact (Inertia.openSourceBoundaryModulus_eq_zero_iff c j v).trans
      ((not_congr (Inertia.openSourcePlaceEquiv_mem_boundary_iff c j x')).trans not_not)

/-- The original open immersion factors through the Cartier complement over any test field. -/
def tameBoundaryComplementHom
    (hD : let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j) :
    Over.mk (j ≫ c) ⟶ Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ c) := by
  let i := (modulusComplement (modulusCurveMap D)).ι
  let h : Set.range j ⊆ Set.range i := (tameBoundaryComplement_range c j D hD).ge
  let f := IsOpenImmersion.lift i j h
  exact Over.homMk f
    ((Category.assoc f i c).symm.trans (congrArg (· ≫ c) (IsOpenImmersion.lift_fac i j h)))

/-- The map to the complement induces the given open immersion on the compactification. -/
theorem tameBoundaryComplementHom_comp
    (hD : let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j) :
    (tameBoundaryComplementHom c j D hD).left ≫ (modulusComplement (modulusCurveMap D)).ι = j :=
  IsOpenImmersion.lift_fac _ _ _

end EtaleFundamentalGroups.Tame
