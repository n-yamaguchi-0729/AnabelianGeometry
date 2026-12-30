/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Nyll.AlgebraicCurves.Models.FunctionFields.FunctionFieldGermRestrictionResidue
public import Nyll.AlgebraicCurves.Differentials.Kaehler.FunctionField
public import Nyll.SchemeTheory.Morphisms.MarkedAffineSectionEvaluation

/-! # Reading the two affine charts in the original function field -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)

/-- Regular sections as elements of the coordinate function field. -/
def chartRead (U : M.C.Opens) [Nonempty U] : Γ(M.C, U) →+* F :=
  M.ffEquiv.symm.toRingHom.comp (algebraMap Γ(M.C, U) M.C.functionField)

theorem chartRead_injective (U : M.C.Opens) [Nonempty U] :
    Function.Injective (M.chartRead U) :=
  M.ffEquiv.symm.injective.comp (M.C.germToFunctionField_injective U)

theorem chartRead_mem (U : M.C.Opens) [Nonempty U] (s : Γ(M.C, U))
    (P : Place K F) (h : (M.placeEquiv.symm P).val ∈ U) :
    M.chartRead U s ∈ P.toValuationSubring :=
  (M.mem_sectionRange_iff U _).mp ⟨s, rfl⟩ P h

theorem exists_chartRead (U : M.C.Opens) [Nonempty U] (f : F)
    (h : ∀ P : Place K F, (M.placeEquiv.symm P).val ∈ U → f ∈ P.toValuationSubring) :
    ∃ s, M.chartRead U s = f := (M.mem_sectionRange_iff U f).mpr h

theorem chartRead_restrict {U V : M.C.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (s : Γ(M.C, U)) :
    M.chartRead V ((M.C.presheaf.map (homOfLE h).op).hom s) = M.chartRead U s :=
  congrArg M.ffEquiv.symm (germToFunctionField_map h s)

theorem chartRead_algebraMap (U : M.C.Opens) [Nonempty U] (a : K) :
    M.chartRead U ((algebraOfHom M.toBase U).algebraMap a) = algebraMap K F a :=
  (congrArg M.ffEquiv.symm (germToFunctionField_algebraMap M.toBase U a)).trans
    (M.ffEquiv.symm_apply_eq.mpr (M.ffEquiv_algebraMap a).symm)

variable [IsAlgClosed K]

theorem placePoint_apply (P : Place K F) (z : Spec (.of K)) :
    (M.pointEquivPlace.symm P).val z = (M.placeEquiv.symm P).val := by
  rw [Subsingleton.elim z (show ↥(Spec (.of K)) from IsLocalRing.closedPoint K)]
  change (pointEquivClosedPoint M.toBase (M.pointEquivPlace.symm P)).val = _
  apply congrArg Subtype.val
  apply M.placeEquiv.injective
  change M.pointEquivPlace (M.pointEquivPlace.symm P) =
    M.placeEquiv (M.placeEquiv.symm P)
  rw [M.pointEquivPlace.apply_symm_apply, M.placeEquiv.apply_symm_apply]

/-- Evaluation by the marked section is the residue in the original function field. -/
theorem chartRead_hasValue (U : M.C.Opens) [Nonempty U] (P : Place K F)
    (h : ⊤ ≤ (M.pointEquivPlace.symm P).val ⁻¹ᵁ U) (s : Γ(M.C, U)) :
    P.HasValue (M.chartRead U s) (affineMarkedSectionEvaluation M.toBase
      (M.pointEquivPlace.symm P).val (M.pointEquivPlace.symm P).property U h s) := by
  obtain ⟨_, hv⟩ :=
    M.ffEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace
      U s (M.pointEquivPlace.symm P) h
  rw [M.pointEquivPlace.apply_symm_apply] at hv
  exact (P.hasValue_iff_vanishesAt_sub _ _).mpr
    (P.toValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hv)

end AlgebraicCurve.CurveModel
