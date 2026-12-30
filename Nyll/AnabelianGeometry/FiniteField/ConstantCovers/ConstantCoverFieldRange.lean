/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldGeometricCriterion
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FullConstantStageComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteCoverFieldRange
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverArithmeticLifts
public import Nyll.SchemeTheory.FunctionFields.GeometricFullConstants
public import Nyll.SchemeTheory.FunctionFields.StructureMorphismNaturality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.FieldTheory.Galois.Infinite
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionTower
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure

/-!
# The selected constant cover is the actual constant function-field stage

The function-field embedding supplied by the original selected cover point
has the fixing subgroup computed from that same point. The finite-base
arithmetic label is literal restriction, so Galois correspondence identifies
its image with the actual compositum. Full constants then identify this
literal image with the existing full-constant degree stage. The resulting
field isomorphism keeps every coefficient in the original ambient closure.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] isIntegral_left_of_isConnected_finiteEtale constantCover_isConnected

private theorem genericSource_base
    {Y : Scheme} [IsIntegral Y] {E Ω : Type} [Field E] [Field Ω]
    (f : Y ⟶ Spec (.of E)) (i : Y.functionField →+* Ω) :
    (Spec.map (CommRingCat.ofHom i) ≫ Y.fromSpecStalk (genericPoint Y)) ≫ f =
      Spec.map (CommRingCat.ofHom (i.comp (AlgebraicCurve.baseToFunctionField f))) := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun q : Spec (.of Y.functionField) ⟶ Spec (.of E) =>
      Spec.map (CommRingCat.ofHom i) ≫ q)
      (AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f)).trans
        (Spec.map_comp _ _).symm)

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f]

omit [Finite k] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω] [GeometricallyConnected f] in
private theorem constantStage_generic_base :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    U.genericExtensionMorphism Ω ≫ f = ξ k Ω := by
  intro algkF algkΩ towerkFΩ
  change (ξ U.functionField Ω ≫ U.fromSpecStalk (genericPoint U)) ≫ f = _
  rw [Category.assoc, AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f]
  change Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)) =
    Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  rw [← Spec.map_comp]
  rfl

/-- The original selected cover embedding has exactly the compositum
image. Any embedding of the constant closure gives the same image over a
finite base; the selected cover point itself is unchanged. -/
theorem constantCoverGenericFieldRange_eq_adjoin
    (E : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ a : κ →ₐ[k] Ω,
    let W := (pullback f).obj (originalConstantFieldCover k E)
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    let := constantCover_genericField_isScalarTower k κ Ω f E
    (IsScalarTower.toAlgHom U.functionField W.left.functionField Ω).fieldRange =
      IntermediateField.adjoin U.functionField ((a.comp E.val).fieldRange : Set Ω) := by
  intro algkF algkΩ towerkFΩ a W algKL algLΩ towerKLΩ
  let β := IsScalarTower.toAlgHom U.functionField W.left.functionField Ω
  let w := arithmeticConstantFieldFiberPoint k E κ f (U.genericExtensionMorphism Ω)
  let g : Over.mk (U.genericExtensionMorphism Ω) ⟶ W.toComma :=
    Over.homMk (arithmeticConstantFieldLift k E κ f (U.genericExtensionMorphism Ω))
      (arithmeticConstantFieldLift_comp k E κ f (U.genericExtensionMorphism Ω))
  have hg : fiberObjEquivHom (U.genericExtensionMorphism Ω) W w = g :=
    (congrArg (fiberObjEquivHom (U.genericExtensionMorphism Ω) W)
      (arithmeticConstantFieldLift_fiberPoint k E κ f
        (U.genericExtensionMorphism Ω))).symm.trans (Equiv.apply_symm_apply _ _)
  have hselected : β.fieldRange.fixingSubgroup =
      (MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w).comap
        (absoluteGenericGaloisToFundamentalGroup U Ω) := by
    have h : (finiteEtaleGenericHomFunctionFieldAlgHom W
        (fiberObjEquivHom (U.genericExtensionMorphism Ω) W w)).fieldRange.fixingSubgroup =
        (MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w).comap
          (absoluteGenericGaloisToFundamentalGroup U Ω) :=
      finiteEtaleGenericFieldRange_fixingSubgroup Ω W w
    rw [hg] at h
    exact h
  let : Algebra κ Ω := a.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  let B := IntermediateField.adjoin U.functionField ((a.comp E.val).fieldRange : Set Ω)
  have hfix : β.fieldRange.fixingSubgroup = B.fixingSubgroup := by
    rw [hselected]
    apply Subgroup.ext
    intro σ
    change (absoluteGenericGaloisToFundamentalGroup U Ω σ) ∈
        MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w ↔ σ ∈ B.fixingSubgroup
    rw [MulAction.mem_stabilizer_iff,
      arithmeticConstantFieldFiberPoint_fixed_iff,
      IntermediateField.mem_fixingSubgroup_iff]
    have hlabel : arithmeticFundamentalGroupHom k κ f (U.genericExtensionMorphism Ω)
        (absoluteGenericGaloisToFundamentalGroup U Ω σ) =
          (σ.restrictScalars k).restrictNormal κ := by
      rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
      exact fieldSource_arithmetic_restriction_of_finite_base k U.functionField κ Ω f
        (U.fromSpecStalk (genericPoint U)) (constantStage_generic_base k Ω f) σ
    rw [hlabel]
    constructor
    · intro hσ
      have hconstants : ∀ x ∈ (a.comp E.val).fieldRange, σ x = x := by
        rintro x ⟨b, rfl⟩
        exact ((σ.restrictScalars k).restrictNormal_commutes κ (b : κ)).symm.trans
          (congrArg (algebraMap κ Ω) (hσ b))
      have hcoeff : σ.toAlgHom.comp B.val = B.val := by
        apply IntermediateField.adjoin_algHom_ext U.functionField
        exact hconstants
      intro x hx
      exact DFunLike.congr_fun hcoeff ⟨x, hx⟩
    · intro hσ b
      apply (algebraMap κ Ω).injective
      exact ((σ.restrictScalars k).restrictNormal_commutes κ (b : κ)).trans
        (hσ (a b) (IntermediateField.subset_adjoin U.functionField _ ⟨b, rfl⟩))
  calc
    β.fieldRange = IntermediateField.fixedField β.fieldRange.fixingSubgroup :=
      (InfiniteGalois.fixedField_fixingSubgroup β.fieldRange).symm
    _ = IntermediateField.fixedField B.fixingSubgroup :=
      congrArg IntermediateField.fixedField hfix
    _ = B := InfiniteGalois.fixedField_fixingSubgroup B

private local instance finiteConstantDegreeSpecFiniteEtale (n : ℕ) [NeZero n] :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k
      (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField))) := by
  have : FiniteDimensional k (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField :=
    (FunctionField.finiteConstantsInClosure k κ n).finiteDimensional
  exact constantField_specMap_isFiniteEtale k _

variable [GeometricallyIntegral f]

/-- For the original geometrically integral curve, the image of its
selected degree-`n` constant cover is the literal original full-constant
degree stage inside the same ambient closure. -/
theorem constantCoverGenericFieldRange_eq_fullConstantDegreeStage (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let W := (pullback f).obj (originalConstantFieldCover k E)
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    let := constantCover_genericField_isScalarTower k κ Ω f E
    (IsScalarTower.toAlgHom U.functionField W.left.functionField Ω).fieldRange =
      (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E W algKL algLΩ towerKLΩ
  let a : κ →ₐ[k] Ω := IsSepClosed.lift
  rw [FunctionField.fullConstantDegreeStage_eq_adjoin_of_fullConstants k U.functionField Ω
    (GeometricallyIntegral.functionField_fullConstants f) n,
    ← FunctionField.finiteConstantsInClosure_fieldRange k κ Ω n a]
  exact constantCoverGenericFieldRange_eq_adjoin k κ Ω f E a

/-- The actual selected covering function field is identified with the
existing degree stage through its original embedding, retaining the
original base function field. -/
def constantCoverFunctionFieldEquivFullConstantDegreeStage (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let W := (pullback f).obj (originalConstantFieldCover k E)
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    let := constantCover_genericField_isScalarTower k κ Ω f E
    W.left.functionField ≃ₐ[U.functionField]
      (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E W algKL algLΩ towerKLΩ
  exact (IsScalarTower.toAlgHom U.functionField W.left.functionField Ω).equivFieldRange.trans
    (IntermediateField.equivOfEq
      (constantCoverGenericFieldRange_eq_fullConstantDegreeStage k κ Ω f n))

/-- Every element retains its exact value in the original ambient closure. -/
theorem constantCoverFunctionFieldEquivFullConstantDegreeStage_apply
    (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let W := (pullback f).obj (originalConstantFieldCover k E)
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    let := constantCover_genericField_isScalarTower k κ Ω f E
    ∀ x : W.left.functionField,
      algebraMap (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField Ω
          (constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n x) =
        algebraMap W.left.functionField Ω x := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E W algKL algLΩ towerKLΩ x
  rfl

/-- The original degree-stage field itself is a generic source of the
actual selected cover, via the coefficient-preserving field isomorphism. -/
def constantDegreeStageGenericSource (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let W := (pullback f).obj (originalConstantFieldCover k E)
    Spec (.of (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField)
      ⟶ W.left := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E W
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  let := constantCover_genericField_isScalarTower k κ Ω f E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n
  exact (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom ≫
    W.left.fromSpecStalk (genericPoint W.left)

/-- The finite constants act on the degree stage through the same selected
cover embedding and its actual structural coefficient map. -/
@[instance_reducible]
def constantDegreeStageConstantAlgebra (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    Algebra (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
      (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField
  let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  let := constantCover_genericField_isScalarTower k κ Ω f E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n
  exact (e.toRingHom.comp (AlgebraicCurve.baseToFunctionField
    (Limits.pullback.fst (originalConstantFieldCover k E).hom f))).toAlgebra

/-- The source's finite-constant square uses the original structural map
of the selected cover, including its actual finite-field coordinate. -/
theorem constantDegreeStageGenericSource_base (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let := constantDegreeStageConstantAlgebra k κ Ω f n
    constantDegreeStageGenericSource k κ Ω f n ≫
        Limits.pullback.fst (originalConstantFieldCover k E).hom f =
      Spec.map (CommRingCat.ofHom (algebraMap E
        (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField)) := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E algES
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  let := constantCover_genericField_isScalarTower k κ Ω f E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n
  let fE : W.left ⟶ Spec (.of E) :=
    Limits.pullback.fst (originalConstantFieldCover k E).hom f
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      W.left.fromSpecStalk (genericPoint W.left)) ≫ fE =
    Spec.map (CommRingCat.ofHom (e.toRingHom.comp (AlgebraicCurve.baseToFunctionField fE)))
  exact genericSource_base fE e.toRingHom

/-- The selected finite-constant algebra extends the original base
algebra of the degree stage. This follows from the actual pullback square. -/
theorem constantDegreeStageConstant_isScalarTower (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let := constantDegreeStageConstantAlgebra k κ Ω f n
    IsScalarTower k E
      (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E algES
  let W := (pullback f).obj (originalConstantFieldCover k E)
  have : IsIntegral ((𝟭 Scheme).obj W.left) := inferInstanceAs (IsIntegral W.left)
  have : IsIntegral (Limits.pullback (originalConstantFieldCover k E).hom f) :=
    inferInstanceAs (IsIntegral W.left)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  let := constantCover_genericField_isScalarTower k κ Ω f E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n
  let fE : W.left ⟶ Spec (.of E) :=
    Limits.pullback.fst (originalConstantFieldCover k E).hom f
  have hcoeff : (AlgebraicCurve.baseToFunctionField fE).comp (algebraMap k E) =
      (algebraMap U.functionField W.left.functionField).comp (algebraMap k U.functionField) := by
    have hspec : Spec.map (CommRingCat.ofHom
        ((AlgebraicCurve.baseToFunctionField fE).comp (algebraMap k E))) =
        Spec.map (CommRingCat.ofHom (AlgebraicCurve.baseToFunctionField (W.hom ≫ f))) := by
      have hbaseE := AlgebraicCurve.fromSpecStalk_genericPoint_comp_base (C := W.left) fE
      have hbase := AlgebraicCurve.fromSpecStalk_genericPoint_comp_base
        (C := W.left) (W.hom ≫ f)
      have hsquare : fE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) = W.hom ≫ f :=
        Limits.pullback.condition
      calc
        _ = Spec.map (CommRingCat.ofHom (AlgebraicCurve.baseToFunctionField fE)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k E)) := Spec.map_comp _ _
        _ = (W.left.fromSpecStalk (genericPoint W.left) ≫ fE) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k E)) :=
          congrArg (fun q : Spec (.of W.left.functionField) ⟶ Spec (.of E) =>
            q ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))) hbaseE.symm
        _ = W.left.fromSpecStalk (genericPoint W.left) ≫
            (fE ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))) := Category.assoc _ _ _
        _ = W.left.fromSpecStalk (genericPoint W.left) ≫ (W.hom ≫ f) :=
          congrArg (fun q : W.left ⟶ Spec (.of k) =>
            W.left.fromSpecStalk (genericPoint W.left) ≫ q) hsquare
        _ = _ := hbase
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)).trans
      (AlgebraicCurve.functionFieldMap_comp_baseToFunctionField f W.hom
        (finiteEtale_hom_denseRange_of_isConnected W)).symm
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro c
  change algebraMap k
      (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField c =
    e (AlgebraicCurve.baseToFunctionField fE (algebraMap k E c))
  exact (IsScalarTower.algebraMap_apply k U.functionField
    (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField c).trans
      ((e.commutes (algebraMap k U.functionField c)).symm.trans
        (congrArg e (RingHom.congr_fun hcoeff c)).symm)

/-- Extending the actual degree-stage generic source to the original
ambient closure gives the original selected geometric point literally. -/
theorem constantDegreeStageGenericSource_extension (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let W := (pullback f).obj (originalConstantFieldCover k E)
    let := constantCoverGenericFieldAlgebra k κ Ω f E
    ξ (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField Ω ≫
        constantDegreeStageGenericSource k κ Ω f n = W.left.genericExtensionMorphism Ω := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E W algLΩ
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCover_genericField_isScalarTower k κ Ω f E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n
  have hcoeff :
      (algebraMap
        (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField Ω).comp
          e.toRingHom = algebraMap W.left.functionField Ω := by
    apply RingHom.ext
    exact constantCoverFunctionFieldEquivFullConstantDegreeStage_apply k κ Ω f n
  change Spec.map (CommRingCat.ofHom (algebraMap
      (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField Ω)) ≫
      (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ W.left.fromSpecStalk (genericPoint W.left)) =
    Spec.map (CommRingCat.ofHom (algebraMap W.left.functionField Ω)) ≫
      W.left.fromSpecStalk (genericPoint W.left)
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcoeff]

/-- The degree-stage point retains the original selected lift to the
constant cover, so it has the exact original geometric base point in `U`. -/
theorem constantDegreeStageGenericSource_extension_comp (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
    let W := (pullback f).obj (originalConstantFieldCover k E)
    (ξ (FunctionField.fullConstantDegreeStage k U.functionField Ω n).toIntermediateField Ω ≫
        constantDegreeStageGenericSource k κ Ω f n) ≫ W.hom = U.genericExtensionMorphism Ω := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField E W
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  rw [constantDegreeStageGenericSource_extension]
  exact constantCover_genericPoint_comp k κ Ω f E

/-- The actual degree-stage source is dominant. -/
theorem constantDegreeStageGenericSource_isDominant (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    IsDominant (constantDegreeStageGenericSource k κ Ω f n) := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField
  let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  let := constantCover_genericField_isScalarTower k κ Ω f E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n
  have : IsDominant (W.left.fromSpecStalk (genericPoint W.left)) :=
    AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint W.left
  change IsDominant ((Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom ≫
    W.left.fromSpecStalk (genericPoint W.left))
  infer_instance

/-- The actual degree-stage source is the same generic preimmersion. -/
theorem constantDegreeStageGenericSource_isPreimmersion (n : ℕ) [NeZero n] :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ [Algebra (RatFunc k) U.functionField]
      [IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField],
    IsPreimmersion (constantDegreeStageGenericSource k κ Ω f n) := by
  intro algkF algkΩ towerkFΩ algRat towerRat functionField
  let E := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  let := constantCover_genericField_isScalarTower k κ Ω f E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω f n
  change IsPreimmersion ((Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom ≫
    W.left.fromSpecStalk (genericPoint W.left))
  infer_instance

end AnabelianGeometry.FiniteField.ArithmeticSection
