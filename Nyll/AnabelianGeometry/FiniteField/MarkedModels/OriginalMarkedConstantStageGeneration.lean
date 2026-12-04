/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedConstantCompositum
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageInclusion
public import Nyll.AlgebraicCurves.FunctionFields.ConstantPullbackGeneration
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.GaloisCohomology.FieldTheory.AlgebraicConstantGeneration
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Generation over the original marked finite constant stage

The same stage inclusion contains the original arithmetic function-field map. The literal
pullback generation theorem consequently supplies generation over the original geometric
constants. The original ground-field square is proved inside the same marked ambient field.

The generic generation theorem then supplies both integrality over the finite stage and
generation by the original constants. Neither conclusion is an input.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AnabelianGeometry.WeightFiltration FunctionField

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosed κ]
  {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
  (M : TameGenericMarking k κ f) (n : ℕ) [NeZero n]

local notation "Y" => (pullback (Spec.algebraMap k κ) f : Scheme)
local notation "L" => Scheme.functionField Y
local notation "Ω" => SeparableClosure (Scheme.functionField X)
local notation "p" => pullback.snd (Spec.algebraMap k κ) f
local notation "d" => pullback.fst (Spec.algebraMap k κ) f
local notation "Eₙ" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k Ω n)
local notation "Fₙ" => constantExtensionStage (K := X.functionField) Eₙ

/-- The original geometric function field is generated, over its actual
coefficient field, by the image of the same finite constant stage. -/
theorem TameGenericMarking.constantStage_adjoin_originalField :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra κ L := (baseToFunctionField d).toAlgebra
    let _ : Algebra Fₙ L :=
      (TameGenericMarking.constantStageInclusion k κ f M n).toAlgebra
    IntermediateField.adjoin κ (Set.range (algebraMap Fₙ L)) = ⊤ := by
  intro originalAlgebra baseAlgebra originalTower coefficientAlgebra stageAlgebra
  have hgen : IntermediateField.adjoin κ
      (Set.range ((p).functionFieldMap
        (TameGenericMarking.projection_denseRange k κ f M))) = ⊤ :=
    constantPullback_adjoin_functionFieldMap κ f (p) (d)
      (IsPullback.of_hasPullback (Spec.algebraMap k κ) f).flip
      (TameGenericMarking.projection_denseRange k κ f M)
  have hfield := TameGenericMarking.constantStageInclusion_original k κ f M n
  have hsubset :
      Set.range ((p).functionFieldMap
        (TameGenericMarking.projection_denseRange k κ f M)) ⊆
        Set.range (algebraMap Fₙ L) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap X.functionField Fₙ x,
      congrArg (fun h : X.functionField →+* L => h x) hfield⟩
  apply top_unique
  rw [← hgen]
  exact IntermediateField.adjoin.mono κ _ _ hsubset

/-- The ground-field map through the same finite stage agrees with the
original coefficient map of the geometric function field. -/
theorem TameGenericMarking.constantStage_scalarTower :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra κ L := (baseToFunctionField d).toAlgebra
    let _ : Algebra k L :=
      ((baseToFunctionField d).comp (algebraMap k κ)).toAlgebra
    let _ : Algebra Fₙ L :=
      (TameGenericMarking.constantStageInclusion k κ f M n).toAlgebra
    IsScalarTower k Fₙ L := by
  intro originalAlgebra baseAlgebra originalTower coefficientAlgebra groundAlgebra stageAlgebra
  let : Algebra κ Ω := M.geometricAlgebra
  have : IsScalarTower k κ Ω := M.coefficientTower
  let : Algebra L Ω := M.fieldAlgebra
  have : IsScalarTower κ L Ω :=
    genericExtensionMorphism_scalarTower_of_coefficient (d) M.overCoefficient
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  apply (algebraMap L Ω).injective
  change algebraMap L Ω (baseToFunctionField d (algebraMap k κ c)) =
    algebraMap L Ω
      (TameGenericMarking.constantStageInclusion k κ f M n (algebraMap k Fₙ c))
  calc
    algebraMap L Ω (baseToFunctionField d (algebraMap k κ c)) =
        algebraMap κ Ω (algebraMap k κ c) :=
      (IsScalarTower.algebraMap_apply κ L Ω (algebraMap k κ c)).symm
    _ = algebraMap k Ω c := (IsScalarTower.algebraMap_apply k κ Ω c).symm
    _ = algebraMap Fₙ Ω (algebraMap k Fₙ c) := rfl
    _ = algebraMap L Ω
        (TameGenericMarking.constantStageInclusion k κ f M n (algebraMap k Fₙ c)) :=
      (TameGenericMarking.constantStageInclusion_apply k κ f M n _).symm

/-- Algebraicity of the original constants, as supplied by the original
constant closure, makes the original geometric field integral over the same
finite stage and generated over it by those same constants. -/
theorem TameGenericMarking.constantStage_isIntegral_and_adjoin
    [Algebra.IsAlgebraic k κ] :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra κ L := (baseToFunctionField d).toAlgebra
    let _ : Algebra Fₙ L :=
      (TameGenericMarking.constantStageInclusion k κ f M n).toAlgebra
    Algebra.IsIntegral Fₙ L ∧
      Algebra.adjoin Fₙ (Set.range (algebraMap κ L)) = ⊤ := by
  intro originalAlgebra baseAlgebra originalTower coefficientAlgebra stageAlgebra
  let : Algebra k L :=
    ((baseToFunctionField d).comp (algebraMap k κ)).toAlgebra
  have : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k Fₙ L :=
    TameGenericMarking.constantStage_scalarTower k κ f M n
  exact Algebra.isIntegral_and_adjoin_of_adjoin_original_eq_top (k := k)
    (TameGenericMarking.constantStage_adjoin_originalField k κ f M n)

end EtaleFundamentalGroups.Tame
