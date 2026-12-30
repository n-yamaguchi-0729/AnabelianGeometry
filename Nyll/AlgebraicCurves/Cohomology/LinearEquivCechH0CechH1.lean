/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

public import Nyll.AlgebraicCurves.Cohomology.LinearEquivCechH0CechH1SectionsOfRangeEqLSpaceOn
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.UnitRangeEqLSpaceOnZero
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfUnitEquivStructureSheafSections

/-! # The unit module realizes the structure sheaf comparison -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve

theorem structureSheafComparison {K : Type u} [Field K] {C :
    Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (h0 : Nonempty 𝒱.U0) (h1 : Nonempty 𝒱.U1) :
    let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    Nonempty ((𝒱.structureSheafSections c).H0 ≃ₗ[K]
        ↥(AlgebraicCurve.cechH0 (AlgebraicCurve.placesOf c 𝒱.U0) (AlgebraicCurve.placesOf c 𝒱.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField))) ∧
    (∀ [Nonempty (𝒱.U0 ⊓ 𝒱.U1 : C.Opens)] (s : (𝒱.cover c).A01),
        (C.germToFunctionField (𝒱.U0 ⊓ 𝒱.U1)).hom s ∈
          AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c 𝒱.U0 ∩ AlgebraicCurve.placesOf c 𝒱.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField)) ∧
      ∃ e : (𝒱.structureSheafSections c).H1 ≃ₗ[K]
          AlgebraicCurve.cechH1 (AlgebraicCurve.placesOf c 𝒱.U0) (AlgebraicCurve.placesOf c 𝒱.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField),
        ∀ [Nonempty (𝒱.U0 ⊓ 𝒱.U1 : C.Opens)] (s : (𝒱.cover c).A01)
          (hs : (C.germToFunctionField (𝒱.U0 ⊓ 𝒱.U1)).hom s ∈
            AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c 𝒱.U0 ∩ AlgebraicCurve.placesOf c
              𝒱.U1)
              (0 : AlgebraicCurve.Divisor K C.functionField)),
          e (Submodule.Quotient.mk s) =
            Submodule.Quotient.mk ⟨(C.germToFunctionField (𝒱.U0 ⊓ 𝒱.U1)).hom s, hs⟩ := by
  intro alg
  let O : C.Modules := SheafOfModules.unit C.ringCatSheaf
  obtain ⟨φ, germ, nat, smul, inj, range⟩ := Scheme.Modules.exists_unit_range_eq_lSpaceOn_zero c
  obtain ⟨⟨a⟩, b, mk⟩ := sectionsComparison 𝒱 c h0 h1 O 0 φ nat smul inj range
  obtain ⟨e0, e1, _, eq⟩ := 𝒱.exists_sectionsOf_unit_equiv_structureSheafSections c
  refine ⟨⟨e0.symm.trans a⟩, ?_, e1.symm.trans b, ?_⟩
  · intro h s
    obtain ⟨hs, _⟩ := mk (show (𝒱.sectionsOf c O).M01 from s)
    erw [germ (𝒱.U0 ⊓ 𝒱.U1)] at hs
    exact hs
  · intro h s hs
    let y : (𝒱.sectionsOf c O).M01 := s
    obtain ⟨hy, he⟩ := mk y
    have undo : e1.symm (Submodule.Quotient.mk (show (𝒱.structureSheafSections c).M01 from s)) =
        Submodule.Quotient.mk y := e1.symm_apply_eq.mpr (eq y).symm
    rw [LinearEquiv.trans_apply, undo, he]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (germ (𝒱.U0 ⊓ 𝒱.U1) (show Γ(O, 𝒱.U0 ⊓ 𝒱.U1) from y)))

theorem nonempty_linearEquiv_cechH0_and_cechH1 {K : Type u} [Field K] {C :
    Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (h0 : Nonempty 𝒱.U0) (h1 : Nonempty 𝒱.U1) :
    let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    Nonempty ((𝒱.structureSheafSections c).H0 ≃ₗ[K]
        ↥(AlgebraicCurve.cechH0 (AlgebraicCurve.placesOf c 𝒱.U0) (AlgebraicCurve.placesOf c 𝒱.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField))) ∧
      Nonempty ((𝒱.structureSheafSections c).H1 ≃ₗ[K]
        AlgebraicCurve.cechH1 (AlgebraicCurve.placesOf c 𝒱.U0) (AlgebraicCurve.placesOf c 𝒱.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField)) := by
  intro alg
  obtain ⟨a, _, e, _⟩ := structureSheafComparison 𝒱 c h0 h1
  exact ⟨a, ⟨e⟩⟩

end AlgebraicCurve
