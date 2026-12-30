/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import Mathlib.RingTheory.Localization.Integral
import Nyll.AlgebraicCurves.Geometry.NonzeroDifferential

/-!
# Nonaffineness of proper integral curves
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.Not_isAffine_of_isProper_of_isCurveOver

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem _root_.AlgebraicCurve.not_isAffine_of_isProper_of_isCurveOver
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c]
    (hK : letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra; IsCurveOver k C.functionField) :
    ¬ IsAffine C := by
  intro hA
  let : IsAffine C := hA
  let : IsFinite c := IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨inferInstance, isAffineHom_of_isAffine c⟩
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  let : Algebra k Γ(C, ⊤) := (c.appTop.hom.comp e.toRingHom).toAlgebra
  let : Algebra k C.functionField := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  let : IsScalarTower k Γ(C, ⊤) C.functionField := IsScalarTower.of_algebraMap_eq' rfl
  let : IsFractionRing Γ(C, ⊤) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C ⊤ (isAffineOpen_top C)
  have : Module.Finite k Γ(C, ⊤) :=
    RingHom.finite_algebraMap.mp (c.finite_appTop.comp
      (RingHom.Finite.of_surjective e.toRingHom e.surjective))
  have : Algebra.IsAlgebraic k C.functionField :=
    isAlgebraic_of_isFractionRing k Γ(C, ⊤) k C.functionField
  let : IsCurveOver k C.functionField := hK
  obtain ⟨t, ht⟩ := AlgebraicCurve.exists_D_ne_zero (K := k) (F := C.functionField)
  obtain ⟨a, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 t
  exact ht (Derivation.map_algebraMap _ a)
end AlgebraicCurves.Models.Proofs.Not_isAffine_of_isProper_of_isCurveOver
end ProofImplementation
