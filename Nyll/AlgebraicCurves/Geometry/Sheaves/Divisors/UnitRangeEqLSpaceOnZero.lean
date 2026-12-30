/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Regular functions as sections with no allowed poles -/

@[expose] public section

open AlgebraicCurve CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem regularFunctions {K : Type u} [Field K] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of K)) [IsIntegral X] [SmoothOfRelativeDimension 1 x]
    (U : X.Opens) (aff : IsAffineOpen U) [Nonempty U] :
    let := (baseToFunctionField x).toAlgebra
    Set.range (algebraMap Γ(X, U) X.functionField) =
      (lSpaceOn (placesOf x U) (0 : Divisor K X.functionField) : Set X.functionField) := by
  intro alg
  ext r
  change r ∈ (algebraMap Γ(X, U) X.functionField).range ↔ r ∈ lSpaceOn _ _
  rw [range_algebraMap_functionField_eq_iInf_of_isAffineOpen x U aff, mem_lSpaceOn_iff]
  simp only [Subring.mem_iInf, zero_apply, WithZero.exp_zero]
  exact forall_congr' fun v => forall_congr' fun _ => Place.mem_iff_adicValuation_le_one v

theorem exists_unit_range_eq_lSpaceOn_zero
    {K : Type u} [Field K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [SmoothOfRelativeDimension 1 x] :
    let := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    let : ∀ U : X.Opens, Module Γ(X, U)
        Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), U) := fun U =>
      ((SheafOfModules.unit X.ringCatSheaf : X.Modules).val.obj (op U)).isModule
    ∃ φ : ∀ U : X.Opens, Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), U) →+
        (X.functionField : Type u),
      (∀ (U : X.Opens) [Nonempty U] (m : Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), U)),
          φ U m = (X.germToFunctionField U).hom (show Γ(X, U) from m)) ∧
      (∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
          ∀ m : Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), U),
            φ V ((Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf : X.Modules)).map
                (homOfLE h).op m)
              = φ U m) ∧
      (∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ((SheafOfModules.unit X.ringCatSheaf :
          X.Modules), U)),
          φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m) ∧
      (∀ U : X.Opens, Nonempty U → Function.Injective (φ U)) ∧
      (∀ U : X.Opens, IsAffineOpen U → Nonempty U →
          Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U)
            (0 : AlgebraicCurve.Divisor K X.functionField) : Set X.functionField)) :=
  by
    classical
    intro alg action
    let F (U : X.Opens) : Γ(X, U) →+ (X.functionField : Type u) :=
      if h : Nonempty U then (X.germToFunctionField U).hom.toAddMonoidHom else 0
    have read (U : X.Opens) [h : Nonempty U] :
        F U = (algebraMap Γ(X, U) X.functionField).toAddMonoidHom := by
      simp only [F, dite_eq_left h]
      rfl
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · intro U h m
      rw [read]
      rfl
    · intro U V sub hv m
      have : Nonempty U := hv.map (Set.inclusion sub)
      rw [read, read]
      change (X.presheaf.map (homOfLE sub).op ≫ X.germToFunctionField V).hom _ =
        (X.germToFunctionField U).hom _
      unfold Scheme.germToFunctionField
      rw [TopCat.Presheaf.germ_res]
    · intro U h a m
      rw [read]
      exact map_mul (algebraMap Γ(X, U) X.functionField) a (show Γ(X, U) from m)
    · intro U h
      rw [read]
      exact X.germToFunctionField_injective U
    · intro U aff h
      rw [read]
      exact regularFunctions x U aff

end AlgebraicGeometry.Scheme.Modules
