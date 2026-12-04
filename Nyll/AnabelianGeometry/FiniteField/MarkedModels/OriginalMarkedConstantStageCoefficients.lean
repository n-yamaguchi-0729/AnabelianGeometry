/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedChartAlgebra
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageInclusion
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantCoefficientLift
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.SeparableClosure

/-!
# Finite coefficients in the original marked geometric chart

The finite constants are recovered through the original marked embedding.
Their inclusion into the marked geometric function field is the original
chart's coefficient map. The literal chart algebra is retained throughout.

The resulting scalar towers use the existing finite-stage inclusion and the
same recovered coefficients. No finite-stage place comparison is needed here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AnabelianGeometry.WeightFiltration FunctionField

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosed κ]
  {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
  (M : TameGenericMarking k κ (j ≫ c)) (n : ℕ) [NeZero n]

local notation "Y" => (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "Lgeom" => Scheme.functionField Y
local notation "Ω₀" => SeparableClosure (Scheme.functionField X)
local notation "d" => pullback.fst (Spec.algebraMap k κ) (j ≫ c)
local notation "Eₙ" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k Ω₀ n)
local notation "Fₙ" => constantExtensionStage (K := X.functionField) Eₙ

/-- The actual finite-stage inclusion and its recovered coefficients form
a commuting square with the original geometric chart's coefficient map. -/
theorem TameGenericMarking.constantStage_coefficientSquare :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra k Ω₀ := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω₀ :=
      genericExtensionMorphism_scalarTower_of_coefficient (j ≫ c) M.overBase
    let _ : Algebra κ Ω₀ := M.geometricAlgebra
    let _ : IsScalarTower k κ Ω₀ := M.coefficientTower
    let a : κ →ₐ[k] Ω₀ := IsScalarTower.toAlgHom k κ Ω₀
    (TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n).comp
        (constantEmbedding (K := X.functionField) Eₙ).toRingHom =
      (algebraMap κ Lgeom).comp (finiteConstantsInClosureLift k κ Ω₀ n a).toRingHom := by
  intro originalAlgebra baseAlgebra originalTower coefficientAlgebra coefficientTower a
  have hchart : algebraMap κ Lgeom = baseToFunctionField d :=
    congrArg
      (fun A : Algebra κ Lgeom =>
        let _ : Algebra κ Lgeom := A
        algebraMap κ Lgeom)
      (originalGeometricOpen_algebra_eq_projection k κ c j)
  apply RingHom.ext
  intro z
  let t : κ := finiteConstantsInClosureLift k κ Ω₀ n a z
  have hz : algebraMap κ Ω₀ t = (z : Ω₀) :=
    finiteConstantsInClosureLift_apply k κ Ω₀ n a z
  have hmem : algebraMap κ Ω₀ t ∈ Eₙ := by
    rw [hz]
    exact z.property
  have ht : (⟨algebraMap κ Ω₀ t, hmem⟩ : Eₙ) = z := Subtype.ext hz
  calc
    TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n
        (constantEmbedding (K := X.functionField) Eₙ z) =
        TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n
          (constantEmbedding (K := X.functionField) Eₙ
            ⟨algebraMap κ Ω₀ t, hmem⟩) :=
      congrArg
        (fun z' : Eₙ => TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n
          (constantEmbedding (K := X.functionField) Eₙ z')) ht.symm
    _ = baseToFunctionField d t :=
      TameGenericMarking.constantStageInclusion_coefficient k κ (j ≫ c) M n t hmem
    _ = algebraMap κ Lgeom t :=
      congrArg (fun h : κ →+* Lgeom => h t) hchart.symm

/-- The same recovered coefficients give the ground-field, original-chart,
finite-stage, and original-ambient scalar towers without changing the chart algebra. -/
theorem TameGenericMarking.constantStage_coefficientTowers :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra k Ω₀ := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω₀ :=
      genericExtensionMorphism_scalarTower_of_coefficient (j ≫ c) M.overBase
    let _ : Algebra κ Ω₀ := M.geometricAlgebra
    let _ : IsScalarTower k κ Ω₀ := M.coefficientTower
    let a : κ →ₐ[k] Ω₀ := IsScalarTower.toAlgHom k κ Ω₀
    let t : Eₙ →ₐ[k] κ := finiteConstantsInClosureLift k κ Ω₀ n a
    let _ : Algebra Eₙ κ := t.toRingHom.toAlgebra
    let _ : Algebra Eₙ Fₙ := constantAlgebra (K := X.functionField) Eₙ
    let _ : Algebra Eₙ Lgeom :=
      ((algebraMap κ Lgeom).comp (algebraMap Eₙ κ)).toAlgebra
    let _ : Algebra Fₙ Lgeom :=
      (TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n).toAlgebra
    IsScalarTower k Eₙ κ ∧ IsScalarTower Eₙ κ Lgeom ∧
      IsScalarTower Eₙ Fₙ Lgeom ∧ IsScalarTower Eₙ κ Ω₀ := by
  intro originalAlgebra baseAlgebra originalTower coefficientAlgebra coefficientTower a t
    finiteCoefficientAlgebra stageConstantAlgebra chartConstantAlgebra stageAlgebra
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact IsScalarTower.of_algebraMap_eq fun x => (t.commutes x).symm
  · exact IsScalarTower.of_algebraMap_eq' rfl
  · exact IsScalarTower.of_algebraMap_eq'
      (TameGenericMarking.constantStage_coefficientSquare k κ c j M n).symm
  · exact IsScalarTower.of_algebraMap_eq fun x =>
      (finiteConstantsInClosureLift_apply k κ Ω₀ n a x).symm

end EtaleFundamentalGroups.Tame
