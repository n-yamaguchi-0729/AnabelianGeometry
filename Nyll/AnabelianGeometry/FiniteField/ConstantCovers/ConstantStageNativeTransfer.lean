/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricNativeRayTransfer
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeArtinCoverTower
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeCoverConjugation
public import Nyll.ProCGroups.Abelian.FirstCoverTowerCovariance
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.ConstantExtensionTowerOrder
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Nyll.GaloisCohomology.Kummer.NativeSemilinearConjugation

/-!
# Native transfer between the actual constant stages

The native absolute group of each original constant function-field stage
maps onto the original arithmetic inverse-image subgroup through its actual
generic source. Both the native and supplied-closure coordinates retain the
same map on full topological abelianizations.

For any two ordered stages, their literal field inclusion and their actual
covering-source squares identify native transfer with relative transfer in
the original group. This holds at every pair of stages, independently of
whether the original boundary has enough distinct closed points to begin
function reconstruction there.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups ProCGroups.Abelian
open FunctionField FunctionField.RayClass LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- The actual fixing subgroups reverse the original divisibility order
of the finite constant fields. -/
theorem constantDegreeOpenNormal_antitone
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n) :
    (constantDegreeOpenNormal k κ n).toSubgroup ≤
      (constantDegreeOpenNormal k κ m).toSubgroup := by
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  intro σ hσ
  apply (IntermediateField.mem_fixingSubgroup_iff
    (finiteConstantsInClosure k κ m).toIntermediateField σ).mpr
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff
    (finiteConstantsInClosure k κ n).toIntermediateField σ).mp hσ x
      (finiteConstantsInClosure_mono k κ hmn hx)

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f] [GeometricallyIntegral f]

variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := f.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]

local notation "K" => U.functionField
local notation "π" => arithmeticFundamentalGroupHom k κ f (U.genericExtensionMorphism Ω)

private local instance stageConstantsFiniteDimensional (n : ℕ) [NeZero n] :
    FiniteDimensional k (finiteConstantsInClosure k κ n).toIntermediateField :=
  (finiteConstantsInClosure k κ n).finiteDimensional

private local instance stageConstantsSpecEtale (n : ℕ) [NeZero n] :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom
      (algebraMap k (finiteConstantsInClosure k κ n).toIntermediateField))) :=
  constantField_specMap_isFiniteEtale k _

private local instance stageCoverConnected (n : ℕ) [NeZero n] :
    IsConnected ((pullback f).obj
      (originalConstantFieldCover k (finiteConstantsInClosure k κ n).toIntermediateField)) := by
  let E := (finiteConstantsInClosure k κ n).toIntermediateField
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : ConnectedSpace ((pullback f).obj (originalConstantFieldCover k E)).left :=
    GeometricallyConnected.geometrically_connectedSpace
      (Spec.map (CommRingCat.ofHom (algebraMap k E)))
      (Limits.pullback.snd (originalConstantFieldCover k E).hom f)
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom f).flip
  exact isConnected_of_connectedSpace_left _

private local instance stageCoverIntegral (n : ℕ) [NeZero n] :
    IsIntegral ((pullback f).obj
      (originalConstantFieldCover k (finiteConstantsInClosure k κ n).toIntermediateField)).left :=
  isIntegral_left_of_isConnected_finiteEtale _

private local instance stageCoverNormal (n : ℕ) [NeZero n] :
    IsNormalIntegral ((pullback f).obj
      (originalConstantFieldCover k (finiteConstantsInClosure k κ n).toIntermediateField)).left :=
  isNormalIntegral_left_of_isConnected_finiteEtale _

section SingleStage

variable (n : ℕ) [NeZero n]

local notation "L" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n))
local notation "p" => constantDegreeStageGenericSource k κ Ω f n
local notation "s" => ξ L (SeparableClosure L) ≫ p
local notation "H" => arithmeticPreimageCover π (constantDegreeOpenNormal k κ n)
local notation "T" => constantStageSourcePreimageEquiv k κ Ω f n
local notation "S" => constantStageSuppliedSourcePreimageEquiv k κ Ω f n
local notation "eΩ" => IsSepClosure.equiv L (SeparableClosure L) Ω

/-- The original native absolute-abelian map onto the actual arithmetic
constant-cover subgroup, retaining the original native generic source. -/
def constantStageNativeAbelianHom :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    localAbsoluteAbelianProfinite L →ₜ* TopologicalAbelianization (H).toSubgroup := by
  intro stageBaseAlgebra stageClosureBaseAlgebra stageClosureBaseTower
  let _ :
      IsSepClosure (fullConstantDegreeStage k K Ω n).toIntermediateField Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K
      (fullConstantDegreeStage k K Ω n).toIntermediateField Ω⟩
  let _ :
      IsDominant (constantDegreeStageGenericSource k κ Ω f n) :=
    constantDegreeStageGenericSource_isDominant k κ Ω f n
  let _ :
      IsPreimmersion (constantDegreeStageGenericSource k κ Ω f n) :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω f n
  exact
    (ContinuousMonoidHom.ofClass (TopologicalAbelianization.congr T)).comp
      (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom L (SeparableClosure L) p))

/-- Supplied-closure and native source coordinates give the same original
abelian map into the actual covering subgroup. -/
theorem constantStageNativeAbelianHom_supplied :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ :
        IsSepClosure (fullConstantDegreeStage k K Ω n).toIntermediateField Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K
        (fullConstantDegreeStage k K Ω n).toIntermediateField Ω⟩
    let _ :
        IsDominant (constantDegreeStageGenericSource k κ Ω f n) :=
      constantDegreeStageGenericSource_isDominant k κ Ω f n
    let _ :
        IsPreimmersion (constantDegreeStageGenericSource k κ Ω f n) :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω f n
    ∀ (a : localAbsoluteAbelianProfinite L),
    constantStageNativeAbelianHom k κ Ω f n a =
      TopologicalAbelianization.congr S (nativeSourceAbelianHomOfClosure p eΩ a) := by
  intro stageBaseAlgebra stageClosureBaseAlgebra stageClosureBaseTower stageSuppliedSepClosure
    stageSourceDominant stageSourcePreimmersion a
  rw [nativeSourceAbelianHomOfClosure_comparison p eΩ a]
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk Gal(SeparableClosure L/L) a
  rfl

/-- Every original constant-cover abelian class has a native absolute
representative, through the actual dominant generic source. -/
theorem constantStageNativeAbelianHom_surjective :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    Function.Surjective (constantStageNativeAbelianHom k κ Ω f n) := by
  intro stageBaseAlgebra stageClosureBaseAlgebra stageClosureBaseTower
  let _ :
      IsSepClosure (fullConstantDegreeStage k K Ω n).toIntermediateField Ω :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K
      (fullConstantDegreeStage k K Ω n).toIntermediateField Ω⟩
  let _ :
      IsDominant (constantDegreeStageGenericSource k κ Ω f n) :=
    constantDegreeStageGenericSource_isDominant k κ Ω f n
  let _ :
      IsPreimmersion (constantDegreeStageGenericSource k κ Ω f n) :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω f n
  intro a
  obtain ⟨b, rfl⟩ := (TopologicalAbelianization.congr T).surjective a
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(s) b
  obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective L (SeparableClosure L) p g
  exact ⟨TopologicalAbelianization.mk Gal(SeparableClosure L/L) σ, rfl⟩

/-- The actual native field action at a constant stage is precisely
original ambient conjugation on its arithmetic covering subgroup. -/
theorem constantStageNativeAbelianHom_conjugation :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ :
        IsSepClosure (fullConstantDegreeStage k K Ω n).toIntermediateField Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K
        (fullConstantDegreeStage k K Ω n).toIntermediateField Ω⟩
    let _ :
        IsDominant (constantDegreeStageGenericSource k κ Ω f n) :=
      constantDegreeStageGenericSource_isDominant k κ Ω f n
    let _ :
        IsPreimmersion (constantDegreeStageGenericSource k κ Ω f n) :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω f n
    ∀ (σ : Gal(Ω/K)) (a : localAbsoluteAbelianProfinite L),
    constantStageNativeAbelianHom k κ Ω f n
        (KummerTheory.nativeSemilinearAbsoluteAbelianEquiv eΩ
          (σ.restrictNormal L).toRingEquiv σ.toRingEquiv
          (fun x : L => (AlgEquiv.restrictNormal_commutes σ L x).symm) a) =
      TopologicalAbelianization.congr
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv (H).toSubgroup
          (fieldSourceAbsoluteGaloisHom K Ω (U.fromSpecStalk (genericPoint U)) σ))
        (constantStageNativeAbelianHom k κ Ω f n a) := by
  intro stageBaseAlgebra stageClosureBaseAlgebra stageClosureBaseTower stageSuppliedSepClosure
    stageSourceDominant stageSourcePreimmersion σ a
  have leftCoordinate := constantStageNativeAbelianHom_supplied k κ Ω f n
    (KummerTheory.nativeSemilinearAbsoluteAbelianEquiv eΩ
      (σ.restrictNormal L).toRingEquiv σ.toRingEquiv
      (fun x : L => (AlgEquiv.restrictNormal_commutes σ L x).symm) a)
  have rightCoordinate := congrArg
    (TopologicalAbelianization.congr
      (ProCGroups.Subgroup.conjNormalContinuousMulEquiv (H).toSubgroup
        (fieldSourceAbsoluteGaloisHom K Ω (U.fromSpecStalk (genericPoint U)) σ)))
    (constantStageNativeAbelianHom_supplied k κ Ω f n a)
  have nativeComparison := nativeSourceAbelianHom_cover_conjugation K L Ω
    ((pullback f).obj (originalConstantFieldCover k
      (finiteConstantsInClosure k κ n).toIntermediateField))
    (U.fromSpecStalk (genericPoint U)) p
    (constantDegreeStageGenericSource_extension_comp k κ Ω f n) H S
    (constantStageSuppliedSourcePreimageEquiv_coe k κ Ω f n) eΩ σ a
  dsimp (config := { instances := true }) only
    [stageBaseAlgebra] at leftCoordinate rightCoordinate nativeComparison ⊢
  exact leftCoordinate.trans (nativeComparison.trans rightCoordinate.symm)

end SingleStage

local notation "I" => GeometricArtinIndex k K Ω
local notation "E" => geometricArtinStageField k K Ω

omit [IsSepClosed κ] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [IsSepClosure U.functionField Ω] [GeometricallyConnected f] [GeometricallyIntegral f] in
/-- The original arithmetic inverse-image subgroups reverse every
actual inclusion in the original constant-stage system. -/
theorem constantStagePreimage_antitone :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i j : I), i ≤ j →
    (arithmeticPreimageCover π (constantDegreeOpenNormal k κ j.degree)).toSubgroup ≤
      (arithmeticPreimageCover π (constantDegreeOpenNormal k κ i.degree)).toSubgroup := by
  intro stageBaseAlgebra stageClosureBaseAlgebra stageClosureBaseTower i j hij
  exact
    arithmeticPreimageCover_mono π (constantDegreeOpenNormal k κ j.degree)
      (constantDegreeOpenNormal k κ i.degree)
      (constantDegreeOpenNormal_antitone k κ ((fullConstantDegreeStage_le_iff k K Ω).mp hij))

/-- The actual native transfer between any two constant stages is the
original relative transfer between their actual arithmetic subgroups. -/
theorem constantStageNativeAbelianHom_transfer :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ (i j : I) (hij : i ≤ j) (a : localAbsoluteAbelianProfinite (E i)),
    constantStageNativeAbelianHom k κ Ω f j.degree
        (geometricNativeAbsoluteTransition k K Ω i j hij a) =
      openNormalInclusionTransfer
        (arithmeticPreimageCover π (constantDegreeOpenNormal k κ j.degree))
        (arithmeticPreimageCover π (constantDegreeOpenNormal k κ i.degree))
        (constantStagePreimage_antitone k κ Ω f i j hij)
        (constantStageNativeAbelianHom k κ Ω f i.degree a) := by
  intro stageBaseAlgebra stageClosureBaseAlgebra stageClosureBaseTower i j hij a
  let stageSuppliedSepClosures : ∀ (n : ℕ) [NeZero n],
      IsSepClosure (fullConstantDegreeStage k K Ω n).toIntermediateField Ω :=
    fun n _ =>
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K
        (fullConstantDegreeStage k K Ω n).toIntermediateField Ω⟩
  let stageSuppliedSourceDominant : ∀ (n : ℕ) [NeZero n],
      IsDominant (constantDegreeStageGenericSource k κ Ω f n) :=
    fun n _ =>
      constantDegreeStageGenericSource_isDominant k κ Ω f n
  let stageSuppliedSourcePreimmersion : ∀ (n : ℕ) [NeZero n],
      IsPreimmersion (constantDegreeStageGenericSource k κ Ω f n) :=
    fun n _ =>
      constantDegreeStageGenericSource_isPreimmersion k κ Ω f n
  let : Algebra (E i) (E j) := (IntermediateField.inclusion hij).toRingHom.toAlgebra
  have : IsScalarTower K (E i) (E j) :=
    IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  have : IsScalarTower (E i) (E j) Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional (E i) (E j) := FiniteDimensional.right K (E i) (E j)
  have : IsGalois (E i) (E j) := IsGalois.tower_top_of_isGalois K (E i) (E j)
  have leftCoordinate := constantStageNativeAbelianHom_supplied k κ Ω f j.degree
    (geometricNativeAbsoluteTransition k K Ω i j hij a)
  have rightCoordinate := congrArg
    (openNormalInclusionTransfer
      (arithmeticPreimageCover π (constantDegreeOpenNormal k κ j.degree))
      (arithmeticPreimageCover π (constantDegreeOpenNormal k κ i.degree))
      (constantStagePreimage_antitone k κ Ω f i j hij))
    (constantStageNativeAbelianHom_supplied k κ Ω f i.degree a)
  have stageAmbientTowerI : IsScalarTower K (E i) Ω :=
    IntermediateField.isScalarTower_mid' (E i).toIntermediateField
  have stageAmbientTowerJ : IsScalarTower K (E j) Ω :=
    IntermediateField.isScalarTower_mid' (E j).toIntermediateField
  have stageSuppliedSepClosureI : IsSepClosure (E i) Ω :=
    stageSuppliedSepClosures i.degree
  have stageSuppliedSepClosureJ : IsSepClosure (E j) Ω :=
    stageSuppliedSepClosures j.degree
  have stageSuppliedSourceDominantI :
      @IsDominant (Spec (.of (E i))) _
        (constantDegreeStageGenericSource k κ Ω f i.degree) :=
    stageSuppliedSourceDominant i.degree
  have stageSuppliedSourceDominantJ :
      @IsDominant (Spec (.of (E j))) _
        (constantDegreeStageGenericSource k κ Ω f j.degree) :=
    stageSuppliedSourceDominant j.degree
  have stageSuppliedSourcePreimmersionI :
      @IsPreimmersion (Spec (.of (E i))) _
        (constantDegreeStageGenericSource k κ Ω f i.degree) :=
    stageSuppliedSourcePreimmersion i.degree
  have stageSuppliedSourcePreimmersionJ :
      @IsPreimmersion (Spec (.of (E j))) _
        (constantDegreeStageGenericSource k κ Ω f j.degree) :=
    stageSuppliedSourcePreimmersion j.degree
  have transferWithAmbientTowers :=
    @nativeAbsoluteTransfer_coverSource_tower K (E i) (E j) Ω
      (inferInstance : Field K) (inferInstance : Field (E i))
      (inferInstance : Field (E j)) (inferInstance : Field Ω)
      (inferInstance : Algebra K (E i)) (inferInstance : Algebra K (E j))
      (inferInstance : Algebra (E i) (E j))
      (inferInstance : Algebra K Ω) (inferInstance : Algebra (E i) Ω)
      (inferInstance : Algebra (E j) Ω) stageAmbientTowerI stageAmbientTowerJ
  have nativeComparison := transferWithAmbientTowers
    (U.fromSpecStalk (genericPoint U))
    ((pullback f).obj (originalConstantFieldCover k
      (finiteConstantsInClosure k κ i.degree).toIntermediateField))
    ((pullback f).obj (originalConstantFieldCover k
      (finiteConstantsInClosure k κ j.degree).toIntermediateField))
    (constantDegreeStageGenericSource k κ Ω f i.degree)
    (constantDegreeStageGenericSource k κ Ω f j.degree)
    (constantDegreeStageGenericSource_extension_comp k κ Ω f i.degree)
    (constantDegreeStageGenericSource_extension_comp k κ Ω f j.degree)
    (arithmeticPreimageCover π (constantDegreeOpenNormal k κ i.degree))
    (arithmeticPreimageCover π (constantDegreeOpenNormal k κ j.degree))
    (constantStagePreimage_antitone k κ Ω f i j hij)
    (constantStageSuppliedSourcePreimageEquiv k κ Ω f i.degree)
    (constantStageSuppliedSourcePreimageEquiv k κ Ω f j.degree)
    (constantStageSuppliedSourcePreimageEquiv_coe k κ Ω f i.degree)
    (constantStageSuppliedSourcePreimageEquiv_coe k κ Ω f j.degree)
    (geometricNativeStageClosureEquiv k K Ω i)
    (geometricNativeStageClosureEquiv k K Ω j) a
  dsimp (config := { instances := true }) only
    [stageBaseAlgebra] at leftCoordinate rightCoordinate nativeComparison ⊢
  exact leftCoordinate.trans (nativeComparison.trans rightCoordinate.symm)

end AnabelianGeometry.FiniteField.ArithmeticSection
