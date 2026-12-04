/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageInclusion
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FullConstantStageComparison
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.PNat.Defs
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs

/-!
# Compatibility and cofinality of the original marked constant stages

For divisible degrees, the already constructed maps of finite constant stages
into the original geometric field commute with the existing intermediate-field
inclusion. This follows from their values under the same original embedding.

When the original constants are algebraic, any finite set of them lies in all
sufficiently divisible original finite stages, beyond any specified initial
degree. Their images in the geometric field are the original coefficient
values, using the existing constant embedding in each stage.

These results do not identify a boundary chart or a place with a finite model,
and do not introduce an arithmetic fundamental-group comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AnabelianGeometry.WeightFiltration FunctionField

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosed κ]
  {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsIntegral (pullback (Spec.algebraMap k κ) f : Scheme)]
  (M : TameGenericMarking k κ f)

local notation "Y" => (pullback (Spec.algebraMap k κ) f : Scheme)
local notation "L" => Scheme.functionField Y
local notation "Ω" => SeparableClosure (Scheme.functionField X)
local notation "d" => pullback.fst (Spec.algebraMap k κ) f

section Compatibility

variable (n m : ℕ) [NeZero n] [NeZero m]

local notation "Eₙ" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k Ω n)
local notation "Eₘ" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k Ω m)
local notation "Fₙ" => constantExtensionStage (K := X.functionField) Eₙ
local notation "Fₘ" => constantExtensionStage (K := X.functionField) Eₘ

/-- The original finite-stage embeddings commute with the actual inclusion
between stages whose degrees divide one another. -/
theorem TameGenericMarking.constantStageInclusion_comp (hnm : n ∣ m) :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let h : (Fₙ).toIntermediateField ≤ (Fₘ).toIntermediateField :=
      IntermediateField.adjoin.mono X.functionField (Eₙ : Set Ω) (Eₘ : Set Ω)
        (finiteConstantsInClosure_mono k Ω hnm)
    (TameGenericMarking.constantStageInclusion k κ f M m).comp
        (IntermediateField.inclusion h).toRingHom =
      TameGenericMarking.constantStageInclusion k κ f M n := by
  intro originalAlgebra baseAlgebra originalTower h
  let : Algebra L Ω := M.fieldAlgebra
  apply RingHom.ext
  intro x
  apply (algebraMap L Ω).injective
  calc
    algebraMap L Ω
        (TameGenericMarking.constantStageInclusion k κ f M m
          (IntermediateField.inclusion h x)) =
        algebraMap Fₘ Ω (IntermediateField.inclusion h x) :=
      TameGenericMarking.constantStageInclusion_apply k κ f M m _
    _ = algebraMap Fₙ Ω x := IntermediateField.coe_inclusion h x
    _ = algebraMap L Ω (TameGenericMarking.constantStageInclusion k κ f M n x) :=
      (TameGenericMarking.constantStageInclusion_apply k κ f M n x).symm

end Compatibility

/-- A finite set of original algebraic constants is represented by its actual
constant embeddings at every sufficiently divisible finite stage, beyond any
given initial degree. The geometric values are the original coefficient map. -/
theorem TameGenericMarking.exists_constantStage_coefficients
    [Algebra.IsAlgebraic k κ] (S : Finset κ) (n₀ : ℕ+) :
    let _ : Algebra k X.functionField := (baseToFunctionField f).toAlgebra
    let _ : Algebra k Ω := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω :=
      genericExtensionMorphism_scalarTower_of_coefficient f M.overBase
    let _ : Algebra κ Ω := M.geometricAlgebra
    ∃ n : ℕ+, (n₀ : ℕ) ∣ (n : ℕ) ∧
      ∀ m : ℕ+, (n : ℕ) ∣ (m : ℕ) →
        let C := FiniteGaloisIntermediateField.toIntermediateField
          (finiteConstantsInClosure k Ω (m : ℕ))
        ∀ c ∈ S, ∃ hc : algebraMap κ Ω c ∈ C,
          TameGenericMarking.constantStageInclusion k κ f M (m : ℕ)
              (constantEmbedding (K := X.functionField) C ⟨algebraMap κ Ω c, hc⟩) =
            baseToFunctionField d c := by
  intro originalAlgebra baseAlgebra originalTower coefficientAlgebra
  have : IsScalarTower k κ Ω := M.coefficientTower
  let D : IntermediateField k κ := IntermediateField.adjoin k (S : Set κ)
  have : FiniteDimensional k D :=
    IntermediateField.finiteDimensional_adjoin
      (fun c _hc => Algebra.IsIntegral.isIntegral (R := k) c)
  let n : ℕ+ := ⟨(n₀ : ℕ) * Module.finrank k D,
    Nat.mul_pos n₀.property (Module.finrank_pos (R := k) (M := D))⟩
  have hDn : Module.finrank k D ∣ (n : ℕ) :=
    ⟨(n₀ : ℕ), Nat.mul_comm _ _⟩
  refine ⟨n, ⟨Module.finrank k D, rfl⟩, ?_⟩
  intro m hnm C c hc
  let Dm : IntermediateField k κ :=
    FiniteGaloisIntermediateField.toIntermediateField
      (finiteConstantsInClosure k κ (m : ℕ))
  have hDDm : D ≤ Dm := le_finiteConstantsInClosure_of_finrank_dvd
    k κ D (m : ℕ) (hDn.trans hnm)
  have hcm : c ∈ Dm := hDDm (IntermediateField.subset_adjoin k (S : Set κ) hc)
  let a : κ →ₐ[k] Ω := IsScalarTower.toAlgHom k κ Ω
  have hfield : (a.comp Dm.val).fieldRange = C :=
    finiteConstantsInClosure_fieldRange k κ Ω (m : ℕ) a
  have hcC : algebraMap κ Ω c ∈ C := by
    rw [← hfield]
    exact ⟨⟨c, hcm⟩, rfl⟩
  exact ⟨hcC,
    TameGenericMarking.constantStageInclusion_coefficient k κ f M (m : ℕ) c hcC⟩

end EtaleFundamentalGroups.Tame
