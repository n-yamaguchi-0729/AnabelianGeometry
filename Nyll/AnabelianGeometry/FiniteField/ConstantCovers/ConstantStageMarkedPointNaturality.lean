/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStagePointCoordinates
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericSourceMarkedCoordinates
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality

/-!
# Marked point naturality on the native constant stages

The first-quotient comparison transports the original marked action to the
canonical closed-point coordinates of each actual finite constant cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open FunctionField EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- The original equivariance square in the coordinates given by two point equivalences. -/
private theorem pointEquivarianceThroughCoordinates
    {P₁ P₂ Q₁ Q₂ : Type*} {G₁ G₂ H₁ H₂ : Type*}
    (B₁ : P₁ ≃ Q₁) (F₀ : P₁ ≃ P₂) (B₂ : P₂ ≃ Q₂)
    (leftOld : G₁ → P₁ → P₁) (rightOld : G₂ → P₂ → P₂)
    (leftStage : H₁ → Q₁ → Q₁) (rightStage : H₂ → Q₂ → Q₂)
    (a : G₁) (b b' : G₂) (u : H₁) (v : H₂) (z : Q₁)
    (hleft : B₁ (leftOld a (B₁.symm z)) = leftStage u (B₁ (B₁.symm z)))
    (hmarked : F₀ (leftOld a (B₁.symm z)) = rightOld b (F₀ (B₁.symm z)))
    (hright : B₂ (rightOld b' (F₀ (B₁.symm z))) = rightStage v (B₂ (F₀ (B₁.symm z))))
    (hsquare : b' = b) :
    (B₁.symm.trans (F₀.trans B₂)) (leftStage u z) =
      rightStage v ((B₁.symm.trans (F₀.trans B₂)) z) := by
  subst b'
  let x := B₁.symm z
  have hreturn := congrArg (leftStage u) (B₁.apply_symm_apply z)
  have hinverse : B₁.symm (leftStage u z) = leftOld a x :=
    B₁.injective ((B₁.apply_symm_apply (leftStage u z)).trans (hleft.trans hreturn).symm)
  change B₂ (F₀ (B₁.symm (leftStage u z))) = rightStage v (B₂ (F₀ x))
  exact (congrArg (fun y => B₂ (F₀ y)) hinverse).trans
    ((congrArg B₂ hmarked).trans hright)


attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantCover_isConnected finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageConstants_isSepClosure
  EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale
  EtaleFundamentalGroups.isNormalIntegral_left_of_isConnected_finiteEtale
  EtaleFundamentalGroups.isLocallyNoetherian_left_finiteEtale

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local instance constantStageMarkedPoint_firstOpenGeometricallyIntegral :
    GeometricallyIntegral (j₁ ≫ c₁) := by
  have : Surjective (j₁ ≫ c₁) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁

local instance constantStageMarkedPoint_firstOpenGeometricallyConnected :
    GeometricallyConnected (j₁ ≫ c₁) := by
  have h := constantStageMarkedPoint_firstOpenGeometricallyIntegral
    (k := k) (c₁ := c₁) (j₁ := j₁)
  have : GeometricallyIrreducible (j₁ ≫ c₁) :=
    (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _ h).2
  exact GeometricallyIrreducible.geometricallyConnected (j₁ ≫ c₁)

local instance constantStageMarkedPoint_secondOpenGeometricallyIntegral :
    GeometricallyIntegral (j₂ ≫ c₂) := by
  have : Surjective (j₂ ≫ c₂) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂

local instance constantStageMarkedPoint_secondOpenGeometricallyConnected :
    GeometricallyConnected (j₂ ≫ c₂) := by
  have h := constantStageMarkedPoint_secondOpenGeometricallyIntegral
    (k := k) (c₂ := c₂) (j₂ := j₂)
  have : GeometricallyIrreducible (j₂ ≫ c₂) :=
    (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _ h).2
  exact GeometricallyIrreducible.geometricallyConnected (j₂ ≫ c₂)

variable [Algebra (RatFunc k) U₁.functionField]
  [let : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField] [FunctionField k U₁.functionField]
  [Algebra (RatFunc k) U₂.functionField]
  [let : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField] [FunctionField k U₂.functionField]
  (n : ℕ) [NeZero n]

local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L₁" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₁.functionField Ω₁
    n))
local notation "L₂" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₂.functionField Ω₂
    n))
local notation "W₁" =>
  (CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))) (originalConstantFieldCover k E)
local notation "W₂" =>
  (CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))) (originalConstantFieldCover k E)
local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁
local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂
local notation "p₁" => constantDegreeStageGenericSource k κ Ω₁ (j₁ ≫ c₁) n
local notation "p₂" => constantDegreeStageGenericSource k κ Ω₂ (j₂ ≫ c₂) n
local notation "s₁" => ξ L₁ (SeparableClosure L₁) ≫ p₁
local notation "s₂" => ξ L₂ (SeparableClosure L₂) ≫ p₂

local instance constantStageMarkedPoint_constantsFiniteDimensional : FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional


local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "πN₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁)) s₁
local notation "πN₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂)) s₂

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ z, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e z) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) z)
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "eN" => constantStageMarkedEquiv k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "heN" => constantStageMarkedEquiv_over_base
  k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "πC₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁))
  (AlgebraicGeometry.Scheme.genericExtensionMorphism (CategoryTheory.Comma.left
    (CategoryTheory.MorphismProperty.Comma.toComma W₁)) (SeparableClosure L₁))
local notation "πC₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂))
  (AlgebraicGeometry.Scheme.genericExtensionMorphism (CategoryTheory.Comma.left
    (CategoryTheory.MorphismProperty.Comma.toComma W₂)) (SeparableClosure L₂))
local notation "B₁" => constantStageCanonicalClosedPointEquiv k κ Ω₁ c₁ j₁ n
local notation "B₂" => constantStageCanonicalClosedPointEquiv k κ Ω₂ c₂ j₂ n
local notation "ψ₁" => constantStageCanonicalFirstPreimageEquiv k κ Ω₁ c₁ j₁ n
local notation "ψ₂" => constantStageCanonicalFirstPreimageEquiv k κ Ω₂ c₂ j₂ n
local notation "A₁" => sourceGenericPointFirstEquiv p₁ E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁))
local notation "A₂" => sourceGenericPointFirstEquiv p₂ E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂))
local notation "e¹" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "F₀" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

omit [AlgebraicGeometry.IsIntegral X₁] [IsNormalIntegral X₁]
  [AlgebraicGeometry.IsIntegral X₂] [IsNormalIntegral X₂] [IsAffine U₁] [IsAffine U₂]
  [IsProper c₁] [IsProper c₂] in
/-- The canonical stage coordinates give the same first-quotient square as the native ones. -/
theorem constantStageCanonicalFirstSquare :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let +zeta stageMarked := eN
    let +zeta stageMarking := heN
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    let _ :
        Algebra (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ (SeparableClosure L₁)
    let _ :
        Algebra (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ (SeparableClosure L₂)
    let _ :
        IsSepClosure (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ (SeparableClosure L₁)
    let _ :
        IsSepClosure (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ (SeparableClosure L₂)
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁)) s₁)) :=
      constantStageSource_isTopologicalGroup k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂)) s₂)) :=
      constantStageSource_isTopologicalGroup k κ Ω₂ (j₂ ≫ c₂) n
    let nativeProjection₁ : π₁ᵉᵗ(s₁) →ₜ* Gal(κ/E) := πN₁
    let nativeProjection₂ : π₁ᵉᵗ(s₂) →ₜ* Gal(κ/E) := πN₂
    let _ : CompactSpace nativeProjection₁.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker nativeProjection₁
    let _ : CompactSpace nativeProjection₂.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker nativeProjection₂
    let nativeFirst :
        ArithmeticFirstQuotient nativeProjection₁.toMonoidHom.ker ≃ₜ*
          ArithmeticFirstQuotient nativeProjection₂.toMonoidHom.ker :=
      firstEquivOfMarked sigma nativeProjection₁ nativeProjection₂ stageMarked stageMarking
    ∀ (g : ArithmeticFirstQuotient nativeProjection₁.toMonoidHom.ker),
      (ψ₂ (A₂ (nativeFirst g)) : ArithmeticFirstQuotient (π₂).toMonoidHom.ker) =
        e¹ (ψ₁ (A₁ g) : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower
    secondBaseAlgebra secondClosureAlgebra secondClosureTower
    firstStageSourceDominant secondStageSourceDominant
    firstStageSourcePreimmersion secondStageSourcePreimmersion
    firstStageNativeFunctionFieldAlgebra secondStageNativeFunctionFieldAlgebra
    firstStageNativeFunctionFieldClosure secondStageNativeFunctionFieldClosure
    constantGaloisT1 firstNativeTopology secondNativeTopology nativeProjection₁ nativeProjection₂
    firstKernelCompact secondKernelCompact nativeFirst g
  have targetCoordinate :=
    constantStageCanonicalFirstPreimageEquiv_native k κ Ω₂ c₂ j₂ n (nativeFirst g)
  have sourceCoordinate :=
    constantStageCanonicalFirstPreimageEquiv_native k κ Ω₁ c₁ j₁ n g
  have nativeSquare := constantStageMarkedEquiv_first
    k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he g
  have targetValue := congrArg Subtype.val targetCoordinate
  have sourceValue := congrArg Subtype.val sourceCoordinate
  have nativeValue := congrArg Subtype.val nativeSquare
  have mappedSource :=
    congrArg (fun v : ArithmeticFirstQuotient (π₁).toMonoidHom.ker => e¹ v) sourceValue
  have composed := targetValue.trans (nativeValue.trans mappedSource.symm)
  with_reducible exact composed

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original marked equivalence intertwines compatible canonical point actions. -/
theorem constantStageCanonicalPointEquivariance :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    let _ :
        Algebra (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ (SeparableClosure L₁)
    let _ :
        Algebra (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ (SeparableClosure L₂)
    let _ :
        IsSepClosure (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ (SeparableClosure L₁)
    let _ :
        IsSepClosure (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ (SeparableClosure L₂)
    let sourcePointAction : MulAction (ArithmeticFirstQuotient (πC₁).toMonoidHom.ker)
        (FirstCoverClosedPoint (U := (W₁).left) jE₁ (SeparableClosure L₁) πC₁) :=
      firstCoverClosedPointAction (U := (W₁).left) jE₁ (SeparableClosure L₁) πC₁
    let targetPointAction : MulAction (ArithmeticFirstQuotient (πC₂).toMonoidHom.ker)
        (FirstCoverClosedPoint (U := (W₂).left) jE₂ (SeparableClosure L₂) πC₂) :=
      firstCoverClosedPointAction (U := (W₂).left) jE₂ (SeparableClosure L₂) πC₂
    let leftCoordinates := B₁
    let markedPoints := F₀
    let rightCoordinates := B₂
    ∀ (gC₁ : ArithmeticFirstQuotient (πC₁).toMonoidHom.ker)
      (gC₂ : ArithmeticFirstQuotient (πC₂).toMonoidHom.ker),
      (ψ₂ gC₂ : ArithmeticFirstQuotient (π₂).toMonoidHom.ker) =
        e¹ (ψ₁ gC₁ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) →
      ∀ (z : FirstCoverClosedPoint jE₁ (SeparableClosure L₁) πC₁),
      (leftCoordinates.symm.trans (markedPoints.trans rightCoordinates))
          (sourcePointAction.toSMul.smul gC₁ z) =
        targetPointAction.toSMul.smul gC₂
          ((leftCoordinates.symm.trans (markedPoints.trans rightCoordinates)) z) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower
    secondBaseAlgebra secondClosureAlgebra secondClosureTower
    firstStageSourceDominant secondStageSourceDominant
    firstStageSourcePreimmersion secondStageSourcePreimmersion
    firstStageNativeFunctionFieldAlgebra secondStageNativeFunctionFieldAlgebra
    firstStageNativeFunctionFieldClosure secondStageNativeFunctionFieldClosure
    sourcePointAction targetPointAction leftCoordinates markedPoints rightCoordinates
    gC₁ gC₂ square z
  let sourcePoint := leftCoordinates.symm z
  let targetPoint := markedPoints sourcePoint
  let originalGroup₁ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker := ψ₁ gC₁
  let originalGroup₂ : ArithmeticFirstQuotient (π₂).toMonoidHom.ker := ψ₂ gC₂
  let markedGroup := e¹ originalGroup₁
  let originalAction₁ := firstCoverClosedPointAction j₁ Ω₁ π₁
  let originalAction₂ := firstCoverClosedPointAction j₂ Ω₂ π₂
  have sourceAction :=
    constantStageCanonicalClosedPointEquiv_smul k κ Ω₁ c₁ j₁ n gC₁ sourcePoint
  have targetAction :=
    constantStageCanonicalClosedPointEquiv_smul k κ Ω₂ c₂ j₂ n gC₂ targetPoint
  have originalAction := firstCoverClosedPointMapOfMarkedSigma_smul
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
    originalGroup₁ sourcePoint
  have result := pointEquivarianceThroughCoordinates leftCoordinates markedPoints rightCoordinates
    originalAction₁.toSMul.smul originalAction₂.toSMul.smul
    sourcePointAction.toSMul.smul targetPointAction.toSMul.smul
    originalGroup₁ markedGroup originalGroup₂ gC₁ gC₂ z
    sourceAction originalAction targetAction square
  exact result


end AnabelianGeometry.FiniteField.ArithmeticSection
