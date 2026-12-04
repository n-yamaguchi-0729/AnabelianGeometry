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
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageCoefficients
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStagePlaces
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalMarkedConstantStageBoundarySplitting
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AlgebraicCurves.Places.ConstantExtension.RationalPlaceIntegralBase
public import Nyll.AlgebraicCurves.Places.ValuationRings.EqComapToValuationSubringEq
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantBoundarySplitting
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionGalois
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantCoefficientLift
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
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Integral valuation-ring inclusions at the original finite constant stages

The independent boundary-splitting owner applies the existing constant-splitting
theorem to the actual original boundary modulus. Its rationality supplier uses
the same geometric place, original arithmetic boundary, and actual finite-stage
restriction at cofinally divisible constant degrees.

The original coefficient embedding, the proved generation equalities and
the existing restriction map then give an integral inclusion of the same
valuation rings. Rational-place uniqueness also retains distinct geometric
places at these stages. No normalization prime is selected here.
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

section Generation

variable (n : ℕ) [NeZero n]

local notation "Eₙ" =>
  FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k Ω₀ n)
local notation "Fₙ" => constantExtensionStage (K := X.functionField) Eₙ

/-- Both previously proved generation equalities hold for the original
chart algebra, transported along its proved literal coefficient equality. -/
theorem TameGenericMarking.constantStage_originalChart_generation :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra k Ω₀ := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω₀ :=
      genericExtensionMorphism_scalarTower_of_coefficient (j ≫ c) M.overBase
    let _ : Algebra Fₙ Lgeom :=
      (TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n).toAlgebra
    IntermediateField.adjoin κ (Set.range (algebraMap Fₙ Lgeom)) = ⊤ ∧
      Algebra.adjoin Fₙ (Set.range (algebraMap κ Lgeom)) = ⊤ := by
  intro originalAlgebra baseAlgebra originalTower stageAlgebra
  let P : Algebra κ Lgeom → Prop := fun A =>
    let _ : Algebra κ Lgeom := A
    IntermediateField.adjoin κ (Set.range (algebraMap Fₙ Lgeom)) = ⊤ ∧
      Algebra.adjoin Fₙ (Set.range (algebraMap κ Lgeom)) = ⊤
  have hprojection : P (baseToFunctionField d).toAlgebra :=
    ⟨TameGenericMarking.constantStage_adjoin_originalField k κ (j ≫ c) M n,
      (TameGenericMarking.constantStage_isIntegral_and_adjoin k κ (j ≫ c) M n).2⟩
  exact @Eq.mp (P (baseToFunctionField d).toAlgebra)
    (P (originalGeometricOpen_algebra k κ c j))
    (congrArg P (originalGeometricOpen_algebra_eq_projection k κ c j).symm) hprojection

end Generation

section Local

variable [SmoothOfRelativeDimension 1 c]

/-- At the specified original finite constant stage, every map from a rational
place's valuation ring to an extending geometric place is integral when it
induces the original stage inclusion in the ambient fields. The same rational
place has at most one geometric extension. All coefficient towers, curve
properties, and generation equalities are derived from the original marking. -/
theorem TameGenericMarking.constantStage_integral_and_unique_at_rationalPlace
    (n : ℕ) [NeZero n] :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra k Ω₀ := M.baseAlgebra
    let _ : IsScalarTower k X.functionField Ω₀ :=
      genericExtensionMorphism_scalarTower_of_coefficient (j ≫ c) M.overBase
    let Eₙ := FiniteGaloisIntermediateField.toIntermediateField
      (finiteConstantsInClosure k Ω₀ n)
    let Fₙ := constantExtensionStage (K := X.functionField) Eₙ
    let _ : Algebra Fₙ Lgeom :=
      (TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n).toAlgebra
    let _ : Algebra Eₙ Fₙ := constantAlgebra (K := X.functionField) Eₙ
    ∀ (W : Place Eₙ Fₙ), W.IsRational → ∀ (v : Place κ Lgeom),
      v.toValuationSubring.comap (algebraMap Fₙ Lgeom) = W.toValuationSubring →
      ∀ (f : W.toValuationSubring →+* v.toValuationSubring),
        (∀ a, (f a : Lgeom) = algebraMap Fₙ Lgeom (a : Fₙ)) →
        f.IsIntegral ∧ ∀ u : Place κ Lgeom,
          u.toValuationSubring.comap (algebraMap Fₙ Lgeom) = W.toValuationSubring →
            u = v := by
  intro originalAlgebra baseAlgebra originalTower Eₙ Fₙ stageAlgebra
    stageConstantAlgebra W hW v hv f hf
  have perfectConstants : PerfectField κ := Algebra.IsAlgebraic.perfectField k
  let pgeo : Spec (.of Lgeom) ⟶ Cbar :=
    (Xbar).fromSpecStalk (genericPoint Xbar) ≫ (jbar)
  have hpgeo : pgeo ≫ (cbar) = Spec.map (CommRingCat.ofHom (algebraMap κ Lgeom)) :=
    (Category.assoc ((Xbar).fromSpecStalk (genericPoint Xbar)) (jbar) (cbar)).trans
      (fromSpecStalk_genericPoint_comp_base (q))
  have geometricCurve : IsCurveOver κ Lgeom :=
    CurveModel.genericFieldSource_isCurveOver (cbar) pgeo hpgeo
  have geometricFiniteType : Algebra.EssFiniteType κ Lgeom :=
    CurveModel.genericFieldSource_essFiniteType (cbar) pgeo hpgeo
  let : Algebra κ Ω₀ := M.geometricAlgebra
  have ambientCoefficientTower : IsScalarTower k κ Ω₀ := M.coefficientTower
  let a : κ →ₐ[k] Ω₀ := IsScalarTower.toAlgHom k κ Ω₀
  let t : Eₙ →ₐ[k] κ := finiteConstantsInClosureLift k κ Ω₀ n a
  let : Algebra Eₙ κ := t.toRingHom.toAlgebra
  let : Algebra Eₙ Lgeom := ((algebraMap κ Lgeom).comp (algebraMap Eₙ κ)).toAlgebra
  have ht := TameGenericMarking.constantStage_coefficientTowers k κ c j M n
  have finiteCoefficientTower : IsScalarTower k Eₙ κ := ht.1
  have geometricCoefficientTower : IsScalarTower Eₙ κ Lgeom := ht.2.1
  have finiteStageTower : IsScalarTower Eₙ Fₙ Lgeom := ht.2.2.1
  have geometricConstantsAlgebraic : Algebra.IsAlgebraic Eₙ κ :=
    Algebra.IsAlgebraic.tower_top (K := k) (L := Eₙ)
  have stageIntegral : Algebra.IsIntegral Fₙ Lgeom :=
    (TameGenericMarking.constantStage_isIntegral_and_adjoin k κ (j ≫ c) M n).1
  have hgeneration :=
    TameGenericMarking.constantStage_originalChart_generation k κ c j M n
  constructor
  · exact Place.constantExtensionRingHom_isIntegral
      (k := Eₙ) (κ := κ) (F := Fₙ) (L := Lgeom)
      hgeneration.1 W hW v hv f hf
  · intro u hu
    exact Place.eq_of_comap_toValuationSubring_eq_of_isRational
      (K := Eₙ) (K' := κ) (F := Fₙ) (F' := Lgeom)
      hgeneration.1 W hW u v hu hv

/-- At the same original finite constant stage, rationality of the actual
restricted place gives integrality of the original valuation-ring map and
uniqueness of its geometric extension. The cofinal boundary theorem below
supplies this rationality from the original boundary data. -/
theorem TameGenericMarking.constantStage_integral_and_unique_of_isRational
    (n : ℕ) [NeZero n] (v : Place κ Lgeom) :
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
    let Eₙ := FiniteGaloisIntermediateField.toIntermediateField
      (finiteConstantsInClosure k Ω₀ n)
    let Fₙ := constantExtensionStage (K := X.functionField) Eₙ
    let _ : Algebra Fₙ Lgeom :=
      (TameGenericMarking.constantStageInclusion k κ (j ≫ c) M n).toAlgebra
    let _ : IsScalarTower X.functionField Fₙ Lgeom :=
      TameGenericMarking.constantStageInclusion_originalScalarTower
        k κ (j ≫ c) M n
    let _ : IsScalarTower k X.functionField Fₙ :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        Subtype.ext (IsScalarTower.algebraMap_apply k X.functionField Ω₀ a))
    let _ : IsScalarTower k Fₙ Lgeom :=
      IsScalarTower.to₁₃₄ k X.functionField Fₙ Lgeom
    let _ : Algebra.IsIntegral Fₙ Lgeom :=
      (TameGenericMarking.constantStage_isIntegral_and_adjoin
        k κ (j ≫ c) M n).1
    let _ : Algebra Eₙ Fₙ := constantAlgebra (K := X.functionField) Eₙ
    let _ : IsScalarTower k Eₙ Fₙ := constantScalarTower (K := X.functionField) Eₙ
    let w : Place k Fₙ := (v.forgetConstants (K := k)).restrict Fₙ
    let W : Place Eₙ Fₙ := w.extendConstants Eₙ
    W.IsRational →
      (Place.restrictInclusion Fₙ (v.forgetConstants (K := k))).IsIntegral ∧
      ∀ u : Place κ Lgeom,
        u.toValuationSubring.comap (algebraMap Fₙ Lgeom) = W.toValuationSubring →
          u = v := by
  intro properIntegral originalAlgebra baseAlgebra ambientTower groundAlgebra
    hdense fieldAlgebra hsq coefficientTower originalTower
    Eₙ Fₙ stageAlgebra originalStageTower groundStageTower
    stageTower stageIntegral stageConstantAlgebra stageConstantTower w W hW
  exact TameGenericMarking.constantStage_integral_and_unique_at_rationalPlace
    k κ c j M n W hW v rfl
    (Place.restrictInclusion Fₙ (v.forgetConstants (K := k)))
    (fun z => Place.coe_restrictInclusion (F := Fₙ) (v.forgetConstants (K := k)) z)

end Local

variable [IsProper c] [SmoothOfRelativeDimension 1 c]

local notation "Mgeo" => originalGeometricOpenPairModel k κ c j

/-- Beyond every initial degree, all sufficiently divisible original finite
constant stages have rational restrictions of every original geometric boundary
place. The literal valuation-ring inclusion is integral, and a geometric place
over each such rational restriction is unique. -/
theorem TameGenericMarking.exists_constantStages_boundary_integral (n₀ : ℕ+) :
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
        W.IsRational ∧
          (Place.restrictInclusion Fₘ (v.forgetConstants (K := k))).IsIntegral ∧
          ∀ u : Place κ Lgeom,
            u.toValuationSubring.comap (algebraMap Fₘ Lgeom) = W.toValuationSubring →
              u = v := by
  intro properIntegral originalAlgebra baseAlgebra ambientTower groundAlgebra
    hdense fieldAlgebra hsq coefficientTower originalTower
  obtain ⟨n, hn₀, hn⟩ :=
    TameGenericMarking.exists_constantStages_boundary_isRational k κ c j M n₀
  refine ⟨n, hn₀, ?_⟩
  intro m hnm Eₘ Fₘ stageAlgebra originalStageTower groundStageTower
    stageTower stageIntegral stageConstantAlgebra stageConstantTower v hv w W
  have hW : W.IsRational := hn m hnm v hv
  have hlocal := TameGenericMarking.constantStage_integral_and_unique_of_isRational
    k κ c j M (m : ℕ) v hW
  exact ⟨hW, hlocal⟩

end EtaleFundamentalGroups.Tame
