/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.SeparableGenericPointAlgebra
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedChartAlgebra
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedConstantCompositum
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageInclusion
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageGeneration
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStagePlaces
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantBoundarySplitting
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Cofinal rational boundary restrictions in the original marked chart

The original boundary modulus supplies a finite family of arithmetic places.
At cofinally divisible constant degrees, every place above that family is
rational over the corresponding finite constant field. The existing direct
restriction theorem places every original geometric boundary place in this
same family, using the original marking, geometric chart, and stage inclusion.

This owner contains only the rationality supplier. Local valuation-ring
integrality and uniqueness use it from their existing consumer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve TopologicalSpace
open AnabelianGeometry.WeightFiltration FunctionField EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

attribute [local instance]
  AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosed κ] [Algebra.IsAlgebraic k κ]
  {C X : Scheme} [IsIntegral X] (c : C ⟶ Spec (.of k))
  [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
  (M : TameGenericMarking k κ (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "Cbar" => (pullback b c : Scheme)
local notation "Xbar" => (pullback b (j ≫ c) : Scheme)
local notation "pX" => pullback.snd b (j ≫ c)
local notation "cbar" => pullback.fst b c
local notation "jbar" => coefficientModelMap b c j
local notation "q" => ((jbar) ≫ (cbar))
local notation "d" => pullback.fst b (j ≫ c)
local notation "Lgeom" => Scheme.functionField Xbar
local notation "Ω₀" => SeparableClosure (Scheme.functionField X)

variable [IsProper c] [SmoothOfRelativeDimension 1 c]

local notation "Mgeo" => originalGeometricOpenPairModel k κ c j

/-- Beyond every initial degree, the same original finite constant stages
have rational restrictions of all original geometric boundary places at every
subsequent multiple. The original modulus supplies the finite splitting family. -/
theorem TameGenericMarking.exists_constantStages_boundary_isRational (n₀ : ℕ+) :
    let _ : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra k Ω₀ := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω₀ :=
      genericExtensionMorphism_scalarTower_of_coefficient (j ≫ c) M.overBase
    let _ : Algebra k Lgeom := ((algebraMap κ Lgeom).comp (algebraMap k κ)).toAlgebra
    let hdense : DenseRange (pX) :=
      TameGenericMarking.projection_denseRange k κ (j ≫ c) M
    let _ : Algebra X.functionField Lgeom := (pX).functionFieldAlgebraOfDenseRange hdense
    let hsq : IsPullback (pX) (q) (j ≫ c) b := by
      rw [originalGeometricOpen_structure k κ c j]
      exact (IsPullback.of_hasPullback b (j ≫ c)).flip
    let _ : IsScalarTower k κ Lgeom := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k X.functionField Lgeom :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (functionFieldMap_constantPullback_commutes (j ≫ c) (pX) (q) hsq hdense a).symm)
    ∃ n : ℕ+, (n₀ : ℕ) ∣ (n : ℕ) ∧ ∀ m : ℕ+, (n : ℕ) ∣ (m : ℕ) →
      let Eₘ := FiniteGaloisIntermediateField.toIntermediateField
        (finiteConstantsInClosure k Ω₀ (m : ℕ))
      let Fₘ := constantExtensionStage (K := X.functionField) Eₘ
      let _ : Algebra Fₘ Lgeom :=
        (TameGenericMarking.constantStageInclusion k κ (j ≫ c) M (m : ℕ)).toAlgebra
      let _ : IsScalarTower X.functionField Fₘ Lgeom :=
        TameGenericMarking.constantStageInclusion_originalScalarTower
          k κ (j ≫ c) M (m : ℕ)
      let _ : IsScalarTower k X.functionField Fₘ :=
        IsScalarTower.of_algebraMap_eq (fun a =>
          Subtype.ext (IsScalarTower.algebraMap_apply k X.functionField Ω₀ a))
      let _ : IsScalarTower k Fₘ Lgeom :=
        IsScalarTower.to₁₃₄ k X.functionField Fₘ Lgeom
      let _ : Algebra.IsIntegral Fₘ Lgeom :=
        (TameGenericMarking.constantStage_isIntegral_and_adjoin
          k κ (j ≫ c) M (m : ℕ)).1
      let _ : Algebra Eₘ Fₘ := constantAlgebra (K := X.functionField) Eₘ
      let _ : IsScalarTower k Eₘ Fₘ := constantScalarTower (K := X.functionField) Eₘ
      ∀ v : Place κ Lgeom,
        v ∈ (Mgeo).openBoundaryPlaces (show Xbar ⟶ (Mgeo).C from jbar) →
        let w : Place k Fₘ := (v.forgetConstants (K := k)).restrict Fₘ
        let W : Place Eₘ Fₘ := w.extendConstants Eₘ
        W.IsRational := by
  intro properIntegral originalAlgebra baseAlgebra ambientTower groundAlgebra
    hdense fieldAlgebra hsq coefficientTower originalTower
  classical
  let p₀ : Spec (.of X.functionField) ⟶ C :=
    X.fromSpecStalk (genericPoint X) ≫ j
  have hp₀ : p₀ ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) :=
    (Category.assoc (X.fromSpecStalk (genericPoint X)) j c).trans
      (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  have originalCurve : IsCurveOver k X.functionField :=
    CurveModel.genericFieldSource_isCurveOver c p₀ hp₀
  let S : Finset (Place k X.functionField) := (openSourceBoundaryModulus c j).support
  let D : IntermediateField k Ω₀ := FiniteGaloisIntermediateField.toIntermediateField
    (finiteConstantsInClosure k Ω₀ (n₀ : ℕ))
  have initialFinite : FiniteDimensional k D :=
    (finiteConstantsInClosure k Ω₀ (n₀ : ℕ)).finiteDimensional
  obtain ⟨n, hn⟩ := exists_constantStage_splitting_places_above (K := X.functionField) D S
  have hn₀ : (n₀ : ℕ) ∣ (n : ℕ) :=
    (finiteConstantsInClosure_le_iff k Ω₀ (n := (n₀ : ℕ)) (m := (n : ℕ))).mp
      (hn n (dvd_refl (n : ℕ))).1
  refine ⟨n, hn₀, ?_⟩
  intro m hnm Eₘ Fₘ stageAlgebra originalStageTower groundStageTower
    stageTower stageIntegral stageConstantAlgebra stageConstantTower v hv w W
  obtain ⟨_, _, _, hboundary⟩ :=
    TameGenericMarking.originalGeometricModel_constantStage_restrict k κ c j M (m : ℕ) v
  have hboundary' : w.restrict X.functionField ∈ openSourceBoundaryPlaces c j :=
    hboundary.mpr hv
  have hmodulus : openSourceBoundaryModulus c j (w.restrict X.functionField) = 1 :=
    (show openSourceBoundaryModulus c j (w.restrict X.functionField) = 1 ↔
      w.restrict X.functionField ∈ openSourceBoundaryPlaces c j from
        openSourceBoundaryModulus_eq_one_iff c j (w.restrict X.functionField)).mpr hboundary'
  have hsupport : w.restrict X.functionField ∈ S :=
    Finsupp.mem_support_iff.mpr (fun hzero => Nat.one_ne_zero (hmodulus.symm.trans hzero))
  exact (hn m hnm).2.2 w hsupport

end EtaleFundamentalGroups.Tame
