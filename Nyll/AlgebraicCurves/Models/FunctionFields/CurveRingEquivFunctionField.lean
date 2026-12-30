/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Mathlib.RingTheory.Etale.Kaehler
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.Differentials.Kaehler.TranscendentalSeparable
import StacksFrontier.AlgebraicGeometry.Curves.UniformizerDifferential
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Differentials and transcendence at the generic point of a smooth curve -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve

section GenericPoint

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  [IsIntegral C] [SmoothOfRelativeDimension 1 c]

/-- The generic fibre of the cotangent bundle computes the differential rank. -/
theorem genericDifferentialRank :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    Module.rank C.functionField Ω[C.functionField⁄K] = 1 := by
  classical
  intro A
  let η := genericPoint C
  let : Algebra K (C.presheaf.stalk η) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop ≫ C.presheaf.germ ⊤ η trivial).hom.toAlgebra
  let _ := Stacks.SmoothAtJacobian.relativeDifferentialStalkModule c η
  obtain ⟨e, _⟩ := exists_relativeDifferentialStalk_kaehlerEquiv c η
  have h := @AlgebraicGeometry.SheafOfModules.rank_stalk_of_isFiniteLocallyFreeOfRank _
    (Scheme.Hom.relativeDifferentials c) 1 (isFiniteLocallyFreeOfRank_relativeDifferentials 1 c) η
  exact e.rank_eq.symm.trans (by simpa only [Nat.cast_one] using! h)

open Algebra in
/-- The generic residue field has positive transcendence degree. -/
theorem genericTranscendence :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    Algebra.Transcendental K C.functionField := by
  intro A
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let η := genericPoint C
  let _ : Algebra K (C.residueField η) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop ≫ C.Γevaluation η).hom.toAlgebra
  let e : C.functionField ≃ₐ[K] C.residueField η :=
    AlgEquiv.ofCommutes (e := genericResidueEquiv C) (fun _ => rfl)
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro alg
  have : Algebra.IsAlgebraic K (C.residueField η) := e.isAlgebraic_iff.mp alg
  have zero : Algebra.trdeg K (C.residueField η) = ((0 : ℕ) : Cardinal) := by
    rw [Nat.cast_zero]
    exact trdeg_eq_zero
  have dim := topologicalKrullDim_eq_trdeg_residueField K C c η (genericPoint_spec C)
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension c 1, zero, Cardinal.toENat_nat,
    ← WithBot.coe_natCast, Nat.cast_zero, Nat.cast_one] at dim
  exact one_ne_zero dim

end GenericPoint

/-- A compatible presentation by another field allows the cotangent calculation
to be made directly on the scheme, even over an imperfect ground field. -/
theorem isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) [IsIntegral C]
    [SmoothOfRelativeDimension 1 c] (φ : F ≃+* C.functionField)
    (hφ : ∀ a : K, φ (algebraMap K F a) = baseToFunctionField c a) :
    IsCurveOver K F := by
  let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
  let e : F ≃ₐ[K] C.functionField := AlgEquiv.ofCommutes (e := φ) hφ
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Algebra.EssFiniteType K F :=
    (Algebra.EssFiniteType.iff_of_algEquiv e).mpr (essFiniteType_functionField c)
  have : Algebra.Transcendental K F := by
    apply Algebra.transcendental_iff_not_isAlgebraic.mpr
    exact fun h => Algebra.transcendental_iff_not_isAlgebraic.mp
      (genericTranscendence c) (e.isAlgebraic_iff.mp h)
  have one : Module.finrank F Ω[F⁄K] = 1 := by
    let _ : Algebra F C.functionField := e.toAlgHom.toRingHom.toAlgebra
    have : IsScalarTower K F C.functionField := IsScalarTower.of_algHom e.toAlgHom
    let i := AlgEquiv.ofBijective (Algebra.ofId F C.functionField) e.bijective
    have : Algebra.FormallyEtale F F :=
      Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
    have : Algebra.FormallyEtale F C.functionField := Algebra.FormallyEtale.of_equiv i
    have cmp := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F
      C.functionField).finrank_eq
    rw [Module.finrank_baseChange] at cmp
    exact cmp.trans (Module.finrank_eq_of_rank_eq (by
      simpa only [Nat.cast_one] using genericDifferentialRank c))
  obtain ⟨_, ht, finite, sep⟩ :=
    exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one one
  exact isCurveOver_of_transcendental ht finite sep

end AlgebraicCurve
