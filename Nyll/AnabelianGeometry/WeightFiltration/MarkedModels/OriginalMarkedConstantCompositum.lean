/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedGenericArithmeticCoefficient
public import Nyll.AlgebraicCurves.FunctionFields.ConstantPullbackGeneration
public import Nyll.AlgebraicCurves.FunctionFields.ConstantPullbackCompositum
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.Normalization.FiniteSeparable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# The original marked geometric field inside its original point field

The existing marking fixes both the original arithmetic generic point and
the original coefficient coordinate. These two equations identify the actual
function-field and coefficient maps into the same separable closure.

The existing generation theorem for the literal pullback and the shared
ambient field-range theorem then identify the image as the actual compositum.
No function-field image, generation, or comparison equality is an input.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve TopologicalSpace
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsSepClosed κ]
  {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme.{u})]

local notation "Y" => (pullback (Spec.algebraMap k κ) f : Scheme)
local notation "L" => Scheme.functionField Y
local notation "Ω" => SeparableClosure (Scheme.functionField X)
local notation "p" => pullback.snd (Spec.algebraMap k κ) f
local notation "d" => pullback.fst (Spec.algebraMap k κ) f

/-- The original marked geometric generic point makes the literal
projection to the original arithmetic scheme have dense image. -/
theorem TameGenericMarking.projection_denseRange
    (M : TameGenericMarking k κ f) : DenseRange (p) := by
  let : Algebra L Ω := M.fieldAlgebra
  have hpoint : (p) (genericPoint Y) = genericPoint X := by
    have h := congrArg
      (fun q : Spec (.of Ω) ⟶ X => q (IsLocalRing.closedPoint Ω)) M.overOriginal
    calc
      (p) (genericPoint Y) =
          (p) ((Y).genericExtensionMorphism Ω (IsLocalRing.closedPoint Ω)) :=
        congrArg (p) ((Y).genericExtensionMorphism_apply_closedPoint Ω).symm
      _ = X.genericExtensionMorphism Ω (IsLocalRing.closedPoint Ω) := h
      _ = genericPoint X := X.genericExtensionMorphism_apply_closedPoint Ω
  rw [denseRange_iff_closure_range, ← Set.univ_subset_iff,
    ← (genericPoint_spec X).def]
  apply closure_mono
  rintro _ rfl
  exact ⟨genericPoint Y, hpoint⟩

/-- The original marking embeds its actual geometric function field as the
compositum of the original arithmetic function field and its marked constants,
inside the original arithmetic separable closure. -/
theorem TameGenericMarking.fieldAlgebra_fieldRange
    (M : TameGenericMarking k κ f) :
    let _ : Algebra κ Ω := M.geometricAlgebra
    let _ : Algebra L Ω := M.fieldAlgebra
    (algebraMap L Ω).fieldRange =
      (IntermediateField.adjoin X.functionField
        (Set.range (algebraMap κ Ω))).toSubfield := by
  intro coefficientAlgebra fieldAlgebra
  let : Algebra κ L := (baseToFunctionField d).toAlgebra
  have hp : DenseRange (p) :=
    TameGenericMarking.projection_denseRange k κ f M
  have hfield :
      (algebraMap L Ω).comp ((p).denseFieldMap hp) =
        algebraMap X.functionField Ω :=
    matchedGeneric_arithmeticFunctionFieldMap_eq (p) hp Ω M.overOriginal
  have htower : IsScalarTower κ L Ω :=
    genericExtensionMorphism_scalarTower_of_coefficient (d) M.overCoefficient
  have hgen : IntermediateField.adjoin κ
      (Set.range ((p).denseFieldMap hp)) = ⊤ :=
    constantPullback_adjoin_functionFieldMap κ f (p) (d)
      (IsPullback.of_hasPullback (Spec.algebraMap k κ) f).flip hp
  have hsub : (algebraMap L Ω).fieldRange = Subfield.closure
      (Set.range ((algebraMap L Ω).comp ((p).denseFieldMap hp)) ∪
        Set.range ((algebraMap L Ω).comp (algebraMap κ L))) := by
    let := ((p).denseFieldMap hp).toAlgebra
    let := ((algebraMap L Ω).comp ((p).denseFieldMap hp)).toAlgebra
    let b : L →ₐ[X.functionField] Ω :=
      { algebraMap L Ω with commutes' := fun _ ↦ rfl }
    have h : b.fieldRange = IntermediateField.adjoin X.functionField
        (Set.range ((algebraMap L Ω).comp (algebraMap κ L))) :=
      fieldRange_eq_adjoin_constants ((p).denseFieldMap hp) hgen (algebraMap L Ω)
    exact (AlgHom.fieldRange_toSubfield b).symm.trans
      ((congrArg IntermediateField.toSubfield h).trans (IntermediateField.adjoin_toSubfield _ _))
  rw [hfield, ← IsScalarTower.algebraMap_eq κ L Ω] at hsub
  exact hsub.trans (IntermediateField.adjoin_toSubfield _ _).symm

end EtaleFundamentalGroups.Tame
