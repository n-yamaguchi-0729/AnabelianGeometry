/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedConstantCompositum
public import Nyll.AnabelianGeometry.WeightFiltration.MatchedGenericArithmeticCoefficient
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantCoefficientLift
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# The original finite constant stages inside the marked geometric field

The original coefficient embedding sends its finite constant field onto the
same finite constant subfield of the original ambient separable closure.
The proved field-range comparison therefore puts each existing constant stage
inside the range of the original marked geometric field.

The inclusion into that geometric field uses the inverse of the original
ring homomorphism onto its range. Its ambient value and its original field
and constant coefficients are retained. No new ambient field, constant
compositum, or unspecified embedding is introduced.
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

/-- The actual finite constant stage is contained in the range of the
original marked geometric field, inside the same original point field. -/
theorem TameGenericMarking.constantStage_le_fieldRange :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra L Ω := M.fieldAlgebra
    (Fₙ).toIntermediateField.toSubfield ≤ (algebraMap L Ω).fieldRange := by
  intro originalAlgebra baseAlgebra originalTower fieldAlgebra
  let : Algebra κ Ω := M.geometricAlgebra
  have : IsScalarTower k κ Ω := M.coefficientTower
  let a : κ →ₐ[k] Ω := IsScalarTower.toAlgHom k κ Ω
  have hconstants : (Eₙ : Set Ω) ⊆ Set.range (algebraMap κ Ω) :=
    finiteConstantsInClosure_le_fieldRange k κ Ω n a
  rw [TameGenericMarking.fieldAlgebra_fieldRange k κ f M]
  exact IntermediateField.adjoin.mono X.functionField
    (Eₙ : Set Ω) (Set.range (algebraMap κ Ω)) hconstants

/-- Include the existing finite constant stage in the original marked
geometric field by the inverse of its original embedding onto its range. -/
noncomputable def TameGenericMarking.constantStageInclusion :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    Fₙ →+* L := by
  intro originalAlgebra baseAlgebra originalTower
  let : Algebra L Ω := M.fieldAlgebra
  exact (algebraMap L Ω).rangeRestrictFieldEquiv.symm.toRingHom.comp
    (Subfield.inclusion (TameGenericMarking.constantStage_le_fieldRange k κ f M n))

/-- In the original ambient field, the constructed inclusion is the
existing inclusion of the same finite constant stage. -/
theorem TameGenericMarking.constantStageInclusion_apply :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra L Ω := M.fieldAlgebra
    ∀ x : Fₙ,
      algebraMap L Ω (TameGenericMarking.constantStageInclusion k κ f M n x) =
        algebraMap Fₙ Ω x := by
  intro originalAlgebra baseAlgebra originalTower fieldAlgebra x
  exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply (algebraMap L Ω)
    (Subfield.inclusion
      (TameGenericMarking.constantStage_le_fieldRange k κ f M n) x)

/-- The existing ambient stage algebra and the constructed inclusion form
one scalar tower through the original marked geometric field. -/
theorem TameGenericMarking.constantStageInclusion_scalarTower :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra L Ω := M.fieldAlgebra
    let _ : Algebra Fₙ L :=
      (TameGenericMarking.constantStageInclusion k κ f M n).toAlgebra
    IsScalarTower Fₙ L Ω := by
  intro originalAlgebra baseAlgebra originalTower fieldAlgebra stageAlgebra
  exact IsScalarTower.of_algebraMap_eq fun x =>
    (TameGenericMarking.constantStageInclusion_apply k κ f M n x).symm

/-- The inclusion restricts to the function-field map of the original
geometric projection, with the original arithmetic field unchanged. -/
theorem TameGenericMarking.constantStageInclusion_original :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    (TameGenericMarking.constantStageInclusion k κ f M n).comp
        (algebraMap X.functionField Fₙ) =
      (p).functionFieldMap (TameGenericMarking.projection_denseRange k κ f M) := by
  intro originalAlgebra baseAlgebra originalTower
  let : Algebra L Ω := M.fieldAlgebra
  have hfield := matchedGeneric_arithmeticFunctionFieldMap_eq
    (p) (TameGenericMarking.projection_denseRange k κ f M) Ω M.overOriginal
  apply RingHom.ext
  intro x
  apply (algebraMap L Ω).injective
  calc
    algebraMap L Ω
        (TameGenericMarking.constantStageInclusion k κ f M n
          (algebraMap X.functionField Fₙ x)) =
        algebraMap Fₙ Ω (algebraMap X.functionField Fₙ x) :=
      TameGenericMarking.constantStageInclusion_apply k κ f M n _
    _ = algebraMap X.functionField Ω x := rfl
    _ = algebraMap L Ω
        ((p).functionFieldMap (TameGenericMarking.projection_denseRange k κ f M) x) :=
      (congrArg (fun h : X.functionField →+* Ω => h x) hfield).symm

/-- The original function-field algebra and the same finite-stage inclusion
form a scalar tower, by their proved original-field square. -/
theorem TameGenericMarking.constantStageInclusion_originalScalarTower :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra X.functionField L :=
      (p).functionFieldAlgebraOfDenseRange
        (TameGenericMarking.projection_denseRange k κ f M)
    let _ : Algebra Fₙ L :=
      (TameGenericMarking.constantStageInclusion k κ f M n).toAlgebra
    IsScalarTower X.functionField Fₙ L := by
  intro originalAlgebra baseAlgebra originalTower fieldAlgebra stageAlgebra
  exact IsScalarTower.of_algebraMap_eq'
    (TameGenericMarking.constantStageInclusion_original k κ f M n).symm

/-- Every original constant whose image belongs to the specified finite
constant field has its original coefficient in the geometric function field. -/
theorem TameGenericMarking.constantStageInclusion_coefficient :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra κ Ω := M.geometricAlgebra
    ∀ (c : κ) (hc : algebraMap κ Ω c ∈ Eₙ),
      TameGenericMarking.constantStageInclusion k κ f M n
          (constantEmbedding (K := X.functionField) Eₙ ⟨algebraMap κ Ω c, hc⟩) =
        baseToFunctionField d c := by
  intro originalAlgebra baseAlgebra originalTower coefficientAlgebra c hc
  let : Algebra L Ω := M.fieldAlgebra
  let : Algebra κ L := (baseToFunctionField d).toAlgebra
  have : IsScalarTower κ L Ω :=
    genericExtensionMorphism_scalarTower_of_coefficient (d) M.overCoefficient
  apply (algebraMap L Ω).injective
  calc
    algebraMap L Ω
        (TameGenericMarking.constantStageInclusion k κ f M n
          (constantEmbedding (K := X.functionField) Eₙ ⟨algebraMap κ Ω c, hc⟩)) =
        algebraMap Fₙ Ω
          (constantEmbedding (K := X.functionField) Eₙ ⟨algebraMap κ Ω c, hc⟩) :=
      TameGenericMarking.constantStageInclusion_apply k κ f M n _
    _ = algebraMap κ Ω c := rfl
    _ = algebraMap L Ω (baseToFunctionField d c) :=
      IsScalarTower.algebraMap_apply κ L Ω c

end EtaleFundamentalGroups.Tame
