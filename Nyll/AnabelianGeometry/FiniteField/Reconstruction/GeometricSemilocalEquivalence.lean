module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourceTower
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SplitBoundaryStage
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeometricSemilocalUnits
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedSemilocalInclusion
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ProCGroups.GroupTheory.EquivalenceOfSurjectiveFamilies

/-! # Reconstruction of the geometric semilocal unit group -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField.RayClass

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

private theorem stageOverlap
    {I : Type*} {A : I → Type*} {B C : Type*} (leStage : I → I → Prop)
    (f : (i : I) → A i → B) (g : (i : I) → A i → C)
    (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Injective (g i))
    (hupper : ∀ i j, ∃ t, leStage i t ∧ leStage j t)
    (hmove : ∀ i j, leStage i j → ∀ a, ∃ b, f j b = f i a ∧ g j b = g i a)
    (i j : I) (a : A i) (b : A j) : f i a = f j b ↔ g i a = g j b := by
  obtain ⟨t, hit, hjt⟩ := hupper i j
  obtain ⟨a', ha', ga'⟩ := hmove i t hit a
  obtain ⟨b', hb', gb'⟩ := hmove j t hjt b
  constructor
  · intro h
    have h' := hf t (ha'.trans (h.trans hb'.symm))
    exact ga'.symm.trans ((congrArg (g t) h').trans gb')
  · intro h
    have h' := hg t (ga'.trans (h.trans gb'.symm))
    exact ha'.symm.trans ((congrArg (f t) h').trans hb')

private theorem exists_equiv_of_directed_stages
    {I : Type*} {A : I → Type*} {B C : Type*} (leStage : I → I → Prop)
    (f : (i : I) → A i → B) (g : (i : I) → A i → C)
    (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Injective (g i))
    (hupper : ∀ i j, ∃ t, leStage i t ∧ leStage j t)
    (hmove : ∀ i j, leStage i j → ∀ a, ∃ b, f j b = f i a ∧ g j b = g i a)
    (hcoverF : ∀ x, ∃ i a, f i a = x) (hcoverG : ∀ x, ∃ i a, g i a = x) :
    ∃ e : B ≃ C, ∀ i a, e (f i a) = g i a := by
  let F : (Σ i, A i) → B := fun a => f a.1 a.2
  let G : (Σ i, A i) → C := fun a => g a.1 a.2
  have hF : Function.Surjective F := by
    intro x
    obtain ⟨i, a, ha⟩ := hcoverF x
    exact ⟨⟨i, a⟩, ha⟩
  have hG : Function.Surjective G := by
    intro x
    obtain ⟨i, a, ha⟩ := hcoverG x
    exact ⟨⟨i, a⟩, ha⟩
  obtain ⟨e, he, _⟩ := Equiv.existsUnique_of_surjective_fiber_iff F G hF hG
    (fun a b => stageOverlap leStage f g hf hg hupper hmove a.1 b.1 a.2 b.2)
  exact ⟨e, fun i a => he ⟨i, a⟩⟩

private theorem exists_mulEquiv_of_directed_stages
    {I : Type*} {A : I → Type*} [∀ i, Monoid (A i)] {B C : Type*} [Monoid B] [Monoid C]
    (leStage : I → I → Prop) (f : (i : I) → A i →* B) (g : (i : I) → A i →* C)
    (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Injective (g i))
    (hupper : ∀ i j, ∃ t, leStage i t ∧ leStage j t)
    (hmove : ∀ i j, leStage i j → ∀ a, ∃ b, f j b = f i a ∧ g j b = g i a)
    (hcoverF : ∀ x, ∃ i a, f i a = x) (hcoverG : ∀ x, ∃ i a, g i a = x) :
    ∃ e : B ≃* C, ∀ i a, e (f i a) = g i a := by
  have overlap := stageOverlap leStage (fun i => (f i : A i → B))
    (fun i => (g i : A i → C)) hf hg hupper hmove
  have common (x y : B) : ∃ (i : I) (a b : A i), f i a = x ∧ f i b = y := by
    obtain ⟨i, a₀, ha₀⟩ := hcoverF x
    obtain ⟨j, b₀, hb₀⟩ := hcoverF y
    obtain ⟨t, hit, hjt⟩ := hupper i j
    obtain ⟨a, ha, _⟩ := hmove i t hit a₀
    obtain ⟨b, hb, _⟩ := hmove j t hjt b₀
    exact ⟨t, a, b, ha.trans ha₀, hb.trans hb₀⟩
  exact (MulEquiv.existsUnique_of_jointlySurjective_fiber_iff
    f g hcoverF hcoverG overlap common).exists

private noncomputable def rationalPlacesOfSupport {E K : Type*}
    [Field E] [Finite E] [Field K] [Algebra E K] [Algebra.EssFiniteType E K] [IsCurveOver E K] :
    rationalPlaceSupport E K ≃ {v : Place E K // v.IsRational} :=
  Equiv.subtypeEquivRight fun v =>
    (mem_rationalPlaceSupport E K v).trans v.isRational_iff_deg_eq_one.symm

private structure GeometricLiftStage (P₁ P₂ U₁ U₂ : Type) [Monoid U₁] [Monoid U₂] where
  places : Type
  units : Type
  [unitMonoid : Monoid units]
  otherPlaces : Type
  otherUnits : Type
  [otherUnitMonoid : Monoid otherUnits]
  sourcePlace : places → P₁
  otherPlace : otherPlaces → P₂
  sourceUnit : units →* U₁
  otherUnit : otherUnits →* U₂
  placeEquiv : places ≃ otherPlaces
  unitEquiv : units ≃* otherUnits

attribute [local instance] GeometricLiftStage.unitMonoid GeometricLiftStage.otherUnitMonoid

private def GeometricLiftStage.targetPlace
    {P₁ P₂ U₁ U₂ : Type} [Monoid U₁] [Monoid U₂]
    (stage : GeometricLiftStage P₁ P₂ U₁ U₂) : stage.places → P₂ :=
  stage.otherPlace ∘ stage.placeEquiv

private def GeometricLiftStage.targetUnit
    {P₁ P₂ U₁ U₂ : Type} [Monoid U₁] [Monoid U₂]
    (stage : GeometricLiftStage P₁ P₂ U₁ U₂) : stage.units →* U₂ :=
  stage.otherUnit.comp stage.unitEquiv.toMonoidHom

private def GeometricLiftStage.PlacesCompatible
    {P₁ P₂ U₁ U₂ : Type} [Monoid U₁] [Monoid U₂]
    (lower upper : GeometricLiftStage P₁ P₂ U₁ U₂) : Prop :=
  ∀ p : lower.places, ∃ q : upper.places,
    upper.sourcePlace q = lower.sourcePlace p ∧ upper.targetPlace q = lower.targetPlace p

private def GeometricLiftStage.UnitsCompatible
    {P₁ P₂ U₁ U₂ : Type} [Monoid U₁] [Monoid U₂]
    (lower upper : GeometricLiftStage P₁ P₂ U₁ U₂) : Prop :=
  ∀ a : lower.units, ∃ b : upper.units,
    upper.sourceUnit b = lower.sourceUnit a ∧ upper.targetUnit b = lower.targetUnit a

private def GeometricLiftStage.MapsInjective
    {P₁ P₂ U₁ U₂ : Type} [Monoid U₁] [Monoid U₂]
    (stage : GeometricLiftStage P₁ P₂ U₁ U₂) : Prop :=
  Function.Injective stage.sourcePlace ∧ Function.Injective stage.otherPlace ∧
    Function.Injective stage.sourceUnit ∧ Function.Injective stage.otherUnit

private def GeometricLiftStage.Covers
    {I P₁ P₂ U₁ U₂ : Type} [Monoid U₁] [Monoid U₂]
    (stages : I → GeometricLiftStage P₁ P₂ U₁ U₂) : Prop :=
  (∀ v, ∃ i a, (stages i).sourcePlace a = v) ∧
  (∀ v, ∃ i a, (stages i).otherPlace a = v) ∧
  (∀ u, ∃ i a, (stages i).sourceUnit a = u) ∧
  (∀ u, ∃ i a, (stages i).otherUnit a = u)

private theorem exists_equivalences_of_geometricLiftStages
    {I P₁ P₂ U₁ U₂ : Type} [Monoid U₁] [Monoid U₂]
    (leStage : I → I → Prop) (stage : I → GeometricLiftStage P₁ P₂ U₁ U₂)
    (hupper : ∀ i j, ∃ t, leStage i t ∧ leStage j t)
    (hCompatibility : ∀ i j, leStage i j →
      (stage i).PlacesCompatible (stage j) ∧ (stage i).UnitsCompatible (stage j))
    (hInjective : ∀ i, (stage i).MapsInjective) (hCovers : GeometricLiftStage.Covers stage) :
    ∃ (v : P₁ ≃ P₂) (ε : U₁ ≃* U₂),
      (∀ i p, v ((stage i).sourcePlace p) = (stage i).targetPlace p) ∧
      (∀ i a, ε ((stage i).sourceUnit a) = (stage i).targetUnit a) := by
  obtain ⟨hp₁, hp₂, hu₁, hu₂⟩ := hCovers
  have hp₂' (v : P₂) : ∃ i p, (stage i).targetPlace p = v := by
    obtain ⟨i, p, hp⟩ := hp₂ v
    refine ⟨i, (stage i).placeEquiv.symm p, ?_⟩
    change (stage i).otherPlace ((stage i).placeEquiv ((stage i).placeEquiv.symm p)) = v
    rw [(stage i).placeEquiv.apply_symm_apply]
    exact hp
  have hu₂' (u : U₂) : ∃ i a, (stage i).targetUnit a = u := by
    obtain ⟨i, a, ha⟩ := hu₂ u
    refine ⟨i, (stage i).unitEquiv.symm a, ?_⟩
    change (stage i).otherUnit ((stage i).unitEquiv ((stage i).unitEquiv.symm a)) = u
    rw [(stage i).unitEquiv.apply_symm_apply]
    exact ha
  obtain ⟨v, hv⟩ := exists_equiv_of_directed_stages leStage
    (fun i => (stage i).sourcePlace) (fun i => (stage i).targetPlace)
    (fun i => (hInjective i).1) (fun i => (hInjective i).2.1.comp (stage i).placeEquiv.injective)
    hupper (fun i j h => (hCompatibility i j h).1) hp₁ hp₂'
  obtain ⟨ε, hε⟩ := exists_mulEquiv_of_directed_stages leStage
    (fun i => (stage i).sourceUnit) (fun i => (stage i).targetUnit)
    (fun i => (hInjective i).2.2.1)
    (fun i => (hInjective i).2.2.2.comp (stage i).unitEquiv.injective)
    hupper (fun i j h => (hCompatibility i j h).2) hu₁ hu₂'
  exact ⟨v, ε, hv, hε⟩

section OriginalNativeCuspRayUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

open AlgebraicCurve FunctionField.RayClass LocalClassFieldTheory

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open TopologicalSpace

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁] [GeometricallyConnected c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂] [GeometricallyConnected c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

/-- Compatible rational places at two stages have the same lift to the
original geometric curve. -/
private theorem constantCoverRationalGeometricPlaceLift_of_restrict
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    [IsFiniteEtale (Spec.algebraMap k E)] [IsFiniteEtale (Spec.algebraMap k F)]
    (hEF : E ≤ F) {C X : Scheme} [IsIntegral C] [IsNormalIntegral C]
    [IsIntegral X] [IsNormalIntegral X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)] :
    have _ : Finite E := Module.finite_of_finite k
    have _ : Finite F := Module.finite_of_finite k
    let KE := (constantBaseChangeCompactification k E (j ≫ c)).functionField
    let KF := (constantBaseChangeCompactification k F (j ≫ c)).functionField
    let _ : Algebra E KE := (baseToFunctionField
      (constantBaseChangeOpen k E c j ≫
        constantBaseChangeCompactificationStructure k E c)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField
      (constantBaseChangeOpen k F c j ≫
        constantBaseChangeCompactificationStructure k F c)).toAlgebra
    let tower := constantCoverSourceTower k κ E F hEF c j
    ∀ (v : {v : Place E KE // v.IsRational}) (w : {w : Place F KF // w.IsRational}),
      tower.restrictPlace w.val = v.val →
      constantCoverRationalGeometricPlaceLift k κ F c j w =
        constantCoverRationalGeometricPlaceLift k κ E c j v := by
  intro finiteE finiteF KE KF coefficientE coefficientF tower v w hvw
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : IsAlgClosure F κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  let W := constantCoverRationalGeometricPlaceLift k κ F c j w
  have hW := constantCoverRationalGeometricPlaceLift_restrict k κ F c j w
  have hrestrict : tower.restrictPlace (constantCoverGeometricPlaceRestrict k κ F c j W) =
      constantCoverGeometricPlaceRestrict k κ E c j W := by
    apply Place.ext
    exact constantCoverGeometricPlaceRestrict_inclusion k κ E c j F hEF W
  exact (constantCoverRationalGeometricPlaceLift_eq k κ E c j v W
    (hrestrict.symm.trans ((congrArg tower.restrictPlace hW).trans hvw))).symm

/-- A supported unit and its image under the finite étale field map have
the same value under the two original geometric embeddings. -/
private theorem constantCoverGeometricSemilocalUnitsMap_of_inclusion
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ]
    [IsFiniteEtale (Spec.algebraMap k E)] [IsFiniteEtale (Spec.algebraMap k F)]
    (hEF : E ≤ F) {C X : Scheme} [IsIntegral C] [IsNormalIntegral C]
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] [GeometricallyConnected c]
    (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    (M : TameGenericMarking k κ (j ≫ c)) :
    let KE := (constantBaseChangeCompactification k E (j ≫ c)).functionField
    let KF := (constantBaseChangeCompactification k F (j ≫ c)).functionField
    let cE := constantBaseChangeCompactificationStructure k E c
    let cF := constantBaseChangeCompactificationStructure k F c
    let jE := constantBaseChangeOpen k E c j
    let jF := constantBaseChangeOpen k F c j
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra KE KF := (constantCoverSourceTower k κ E F hEF c j).functionFields
    let m := Inertia.openSourceBoundaryModulus cE jE
    let n := Inertia.openSourceBoundaryModulus cF jF
    ∀ (S : Finset (Place E KE)) (T : Finset (Place F KF))
      (u : semilocalUnitsWithDivisorSupport m S) (v : semilocalUnitsWithDivisorSupport n T),
      v.val = Units.map (algebraMap KE KF) u.val →
        TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ F c j M T v =
          TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ E c j M S u := by
  intro KE KF cE cF jE jF coefficientE coefficientF fields m n S T u v hv
  let f := constantCoverGeometricFunctionFieldMap k κ E c j
  let g := constantCoverGeometricFunctionFieldMap k κ F c j
  have hfg : g.comp (algebraMap KE KF) = f :=
    constantCoverGeometricFunctionFieldMap_inclusion k κ E c j F hEF
  apply Subtype.ext
  rw [TameGenericMarking.constantCoverGeometricSemilocalUnitsMap_coe,
    TameGenericMarking.constantCoverGeometricSemilocalUnitsMap_coe]
  apply Units.ext
  change g (v.val : KF) = f (u.val : KE)
  exact (congrArg (fun a : KFˣ => g (a : KF)) hv).trans (DFunLike.congr_fun hfg (u.val : KE))

/-- The geometric place and function maps retain their original realizations
at every finite constant stage above the chosen boundary-splitting field. -/
@[expose] def NativeGeometricSemilocalStageComparison
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (ε :
      let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
        (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
      let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
        (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
      semilocalUnits D₁ ≃* semilocalUnits D₂)
    (E₀ : IntermediateField k κ) : Prop :=
  ∀ (E : IntermediateField k κ) [FiniteDimensional k E], E₀ ≤ E →
    have _ : Finite E := Module.finite_of_finite k
    have _ : IsAlgClosure E κ :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
    have _ : IsSepClosure E κ :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
    have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
      constantField_specMap_isFiniteEtale k E
    let WE₁ := CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))
      (originalConstantFieldCover k E)
    let WE₂ := CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))
      (originalConstantFieldCover k E)
    let cE₁ := constantBaseChangeCompactificationStructure k E c₁
    let cE₂ := constantBaseChangeCompactificationStructure k E c₂
    let jE₁ := constantBaseChangeOpen k E c₁ j₁
    let jE₂ := constantBaseChangeOpen k E c₂ j₂
    let _ : Algebra E WE₁.left.functionField :=
      (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E WE₂.left.functionField :=
      (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let pE₁ := WE₁.left.fromSpecStalk (genericPoint WE₁.left)
    let pE₂ := WE₂.left.fromSpecStalk (genericPoint WE₂.left)
    have hpE₁ : pE₁ ≫ (jE₁ ≫ cE₁) =
        Spec.map (CommRingCat.ofHom (algebraMap E WE₁.left.functionField)) :=
      fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
    have hpE₂ : pE₂ ≫ (jE₂ ≫ cE₂) =
        Spec.map (CommRingCat.ofHom (algebraMap E WE₂.left.functionField)) :=
      fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
    let A₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) pE₁ hpE₁
    let A₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) pE₂ hpE₂
    let _ : Algebra (RatFunc E) WE₁.left.functionField := A₁.val
    let _ : Algebra (RatFunc E) WE₂.left.functionField := A₂.val
    have _ : IsScalarTower E (RatFunc E) WE₁.left.functionField := A₁.property.1
    have _ : IsScalarTower E (RatFunc E) WE₂.left.functionField := A₂.property.1
    have _ : FunctionField E WE₁.left.functionField := A₁.property.2.1
    have _ : FunctionField E WE₂.left.functionField := A₂.property.2.1
    have _ : HasPrincipalDivisors E WE₁.left.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) pE₁ hpE₁
    have _ : HasPrincipalDivisors E WE₂.left.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) pE₂ hpE₂
    have _ : IsCurveOver E WE₁.left.functionField :=
      FunctionField.isCurveOver E WE₁.left.functionField
    have _ : IsCurveOver E WE₂.left.functionField :=
      FunctionField.isCurveOver E WE₂.left.functionField
    have _ : Algebra.EssFiniteType E WE₁.left.functionField :=
      FunctionField.essFiniteType E WE₁.left.functionField
    have _ : Algebra.EssFiniteType E WE₂.left.functionField :=
      FunctionField.essFiniteType E WE₂.left.functionField
    let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
    let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
    let T₁ := rationalPlaceSupport E WE₁.left.functionField
    let T₂ := rationalPlaceSupport E WE₂.left.functionField
    let ρ := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    let q₁ := fun P : T₁ => constantCoverRationalGeometricPlaceLift k κ E c₁ j₁
      ⟨P.val, P.val.isRational_iff_deg_eq_one.mpr
        ((mem_rationalPlaceSupport E WE₁.left.functionField P.val).mp P.property)⟩
    let q₂ := fun P : T₂ => constantCoverRationalGeometricPlaceLift k κ E c₂ j₂
      ⟨P.val, P.val.isRational_iff_deg_eq_one.mpr
        ((mem_rationalPlaceSupport E WE₂.left.functionField P.val).mp P.property)⟩
    let a₁ := TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ E c₁ j₁
      (tameCuspMarking k κ c₁ j₁).toTameGenericMarking T₁
    let a₂ := TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ E c₂ j₂
      (tameCuspMarking k κ c₂ j₂).toTameGenericMarking T₂
    ∃ (e : T₁ ≃ T₂) (hz : ∀ P : T₁, m₁ P.val = 0 ↔ m₂ (e P).val = 0)
      (η : semilocalUnitsWithDivisorSupport m₁ T₁ ≃*
        semilocalUnitsWithDivisorSupport m₂ T₂),
      RationalSupportFrobeniusComparison m₁ m₂ e ρ.toMulEquiv hz ∧
      (∀ P, v (q₁ P) = q₂ (e P)) ∧
      (∀ a, ε (a₁ a) = a₂ (η a)) ∧
      RationalSupportSemilocalArtinComparison m₁ m₂ e η ρ.toMulEquiv ∧
      RationalSupportSemilocalOrderComparison m₁ m₂ e η ∧
      (∀ (a : semilocalUnitsWithDivisorSupport m₁ T₁) (P : T₁)
        (_ : m₁ P.val = 1) (_ : m₂ (e P).val = 1),
        P.val.HasValue (a.val : WE₁.left.functionField) 1 ↔
          (e P).val.HasValue ((η a).val : WE₂.left.functionField) 1)

/-- The place and unit coordinates of one actual finite constant stage. -/
private noncomputable def nativeGeometricLiftStage
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂)
    (hstages : NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ)
    (E : IntermediateField k κ) [FiniteDimensional k E] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (_ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E)
      (_ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E),
      GeometricLiftStage (Place κ (Y₁).functionField) (Place κ (Y₂).functionField)
        (semilocalUnits D₁) (semilocalUnits D₂) := by
  intro originalCoefficient₁ originalCoefficient₂ D₁ D₂ hd₁ hd₂
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
  have : Finite E := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let K₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).functionField
  let K₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).functionField
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let p₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₁ ≫ c₁)))
  let p₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₂ ≫ c₂)))
  have hbase₁ := fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
  have hbase₂ := fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
  let L₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) p₁ hbase₁
  let L₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) p₂ hbase₂
  let := L₁.val
  let := L₂.val
  have := L₁.property.1
  have := L₂.property.1
  have := L₁.property.2.1
  have := L₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) p₁ hbase₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) p₂ hbase₂
  have := FunctionField.isCurveOver E K₁
  have := FunctionField.isCurveOver E K₂
  have := FunctionField.essFiniteType E K₁
  have := FunctionField.essFiniteType E K₂
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  have native := hstages E hd₁ hd₂
  let places := native.choose
  let units := native.choose_spec.choose
  let T₁ := rationalPlaceSupport E K₁
  let T₂ := rationalPlaceSupport E K₂
  let a₁ := TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ E c₁ j₁ M₁ T₁
  let a₂ := TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ E c₂ j₂ M₂ T₂
  exact {
    places := T₁
    units := semilocalUnitsWithDivisorSupport m₁ T₁
    unitMonoid := inferInstance
    otherPlaces := T₂
    otherUnits := semilocalUnitsWithDivisorSupport m₂ T₂
    otherUnitMonoid := inferInstance
    sourcePlace := fun P => constantCoverRationalGeometricPlaceLift
      k κ E c₁ j₁ (rationalPlacesOfSupport P)
    otherPlace := fun P => constantCoverRationalGeometricPlaceLift
      k κ E c₂ j₂ (rationalPlacesOfSupport P)
    sourceUnit := a₁
    otherUnit := a₂
    placeEquiv := places.equiv
    unitEquiv := units.equiv
  }

private abbrev CofinalConstantStages {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    (E₀ : IntermediateField k κ) :=
  {E : IntermediateField k κ // FiniteDimensional k E ∧ E₀ ≤ E}

private noncomputable def nativeGeometricLiftStages
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂)
    (hstages : NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ)
    (E₀ : IntermediateField k κ) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (_ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E₀)
      (_ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E₀),
      CofinalConstantStages E₀ →
        GeometricLiftStage (Place κ (Y₁).functionField) (Place κ (Y₂).functionField)
          (semilocalUnits D₁) (semilocalUnits D₂) := by
  intro originalCoefficient₁ originalCoefficient₂ D₁ D₂ hd₁ hd₂ i
  have : FiniteDimensional k i.val := i.property.1
  exact nativeGeometricLiftStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages i.val
    (fun v hv => (hd₁ v hv).trans (IntermediateField.finrank_dvd_of_le_right i.property.2))
    (fun v hv => (hd₂ v hv).trans (IntermediateField.finrank_dvd_of_le_right i.property.2))

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
private theorem nativeGeometricLiftStage_injective
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂)
    (hstages : NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ)
    (E : IntermediateField k κ) [FiniteDimensional k E] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (hd₁ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E)
      (hd₂ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E),
      (nativeGeometricLiftStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages E hd₁ hd₂).MapsInjective := by
  intro originalCoefficient₁ originalCoefficient₂ hd₁ hd₂
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
  have : Finite E := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let K₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).functionField
  let K₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).functionField
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let p₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₁ ≫ c₁)))
  let p₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₂ ≫ c₂)))
  have hbase₁ := fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
  have hbase₂ := fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
  let L₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) p₁ hbase₁
  let L₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) p₂ hbase₂
  let := L₁.val
  let := L₂.val
  have := L₁.property.1
  have := L₂.property.1
  have := L₁.property.2.1
  have := L₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) p₁ hbase₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) p₂ hbase₂
  have := FunctionField.isCurveOver E K₁
  have := FunctionField.isCurveOver E K₂
  have := FunctionField.essFiniteType E K₁
  have := FunctionField.essFiniteType E K₂
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let T₁ := rationalPlaceSupport E K₁
  let T₂ := rationalPlaceSupport E K₂
  unfold GeometricLiftStage.MapsInjective
  exact ⟨(constantCoverRationalGeometricPlaceLift_injective k κ E c₁ j₁).comp
      (rationalPlacesOfSupport (E := E) (K := K₁)).injective,
    (constantCoverRationalGeometricPlaceLift_injective k κ E c₂ j₂).comp
      (rationalPlacesOfSupport (E := E) (K := K₂)).injective,
    TameGenericMarking.constantCoverGeometricSemilocalUnitsMap_injective k κ E c₁ j₁ M₁ T₁,
    TameGenericMarking.constantCoverGeometricSemilocalUnitsMap_injective k κ E c₂ j₂ M₂ T₂⟩

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
private theorem nativeGeometricLiftStages_cover
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂)
    (hstages : NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ)
    (E₀ : IntermediateField k κ) [FiniteDimensional k E₀] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (hd₁ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E₀)
      (hd₂ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E₀),
      GeometricLiftStage.Covers (nativeGeometricLiftStages k κ c₁ c₂ j₁ j₂
        sigma Φ hΦ τ hstages E₀ hd₁ hd₂) := by
  intro originalCoefficient₁ originalCoefficient₂ hd₁ hd₂
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
  have : IsAlgClosure E₀ κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E₀⟩
  have : IsSepClosure E₀ κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₀ κ⟩
  have : IsFiniteEtale (Spec.algebraMap k E₀) := constantField_specMap_isFiniteEtale k E₀
  unfold GeometricLiftStage.Covers
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W
    obtain ⟨F, hF, hLift⟩ := TameGenericMarking.exists_constantCover_rationalPlace
      k κ E₀ c₁ j₁ M₁ W
    have : FiniteDimensional k F := hF
    obtain ⟨h₀F, hrat⟩ := hLift
    let i : CofinalConstantStages E₀ := ⟨F, hF, h₀F⟩
    have : Finite F := Module.finite_of_finite k
    have : IsFiniteEtale (Spec.algebraMap k F) := constantField_specMap_isFiniteEtale k F
    let Z := constantBaseChangeCompactification k F (j₁ ≫ c₁)
    let cF := constantBaseChangeCompactificationStructure k F c₁
    let jF := constantBaseChangeOpen k F c₁ j₁
    let := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let p := Z.fromSpecStalk (genericPoint Z)
    have hbase := fromSpecStalk_genericPoint_comp_base (jF ≫ cF)
    have := CurveModel.genericFieldSource_isCurveOver (jF ≫ cF) p hbase
    have := CurveModel.genericFieldSource_essFiniteType (jF ≫ cF) p hbase
    let r := constantCoverGeometricPlaceRestrict k κ F c₁ j₁ W
    let q : rationalPlaceSupport F Z.functionField := rationalPlacesOfSupport.symm ⟨r, hrat⟩
    exact ⟨i, q, constantCoverRationalGeometricPlaceLift_eq k κ F c₁ j₁
      (rationalPlacesOfSupport q) W rfl⟩
  · intro W
    obtain ⟨F, hF, hLift⟩ := TameGenericMarking.exists_constantCover_rationalPlace
      k κ E₀ c₂ j₂ M₂ W
    have : FiniteDimensional k F := hF
    obtain ⟨h₀F, hrat⟩ := hLift
    let i : CofinalConstantStages E₀ := ⟨F, hF, h₀F⟩
    have : Finite F := Module.finite_of_finite k
    have : IsFiniteEtale (Spec.algebraMap k F) := constantField_specMap_isFiniteEtale k F
    let Z := constantBaseChangeCompactification k F (j₂ ≫ c₂)
    let cF := constantBaseChangeCompactificationStructure k F c₂
    let jF := constantBaseChangeOpen k F c₂ j₂
    let := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let p := Z.fromSpecStalk (genericPoint Z)
    have hbase := fromSpecStalk_genericPoint_comp_base (jF ≫ cF)
    have := CurveModel.genericFieldSource_isCurveOver (jF ≫ cF) p hbase
    have := CurveModel.genericFieldSource_essFiniteType (jF ≫ cF) p hbase
    let r := constantCoverGeometricPlaceRestrict k κ F c₂ j₂ W
    let q : rationalPlaceSupport F Z.functionField := rationalPlacesOfSupport.symm ⟨r, hrat⟩
    exact ⟨i, q, constantCoverRationalGeometricPlaceLift_eq k κ F c₂ j₂
      (rationalPlacesOfSupport q) W rfl⟩
  · intro u
    obtain ⟨F, hF, hLift⟩ := TameGenericMarking.exists_constantCover_rationalSupport_semilocalUnit
      k κ E₀ c₁ j₁ M₁ u
    have : FiniteDimensional k F := hF
    obtain ⟨h₀F, _, b, hb⟩ := hLift
    let i : CofinalConstantStages E₀ := ⟨F, hF, h₀F⟩
    exact ⟨i, b, Subtype.ext hb⟩
  · intro u
    obtain ⟨F, hF, hLift⟩ := TameGenericMarking.exists_constantCover_rationalSupport_semilocalUnit
      k κ E₀ c₂ j₂ M₂ u
    have : FiniteDimensional k F := hF
    obtain ⟨h₀F, _, b, hb⟩ := hLift
    let i : CofinalConstantStages E₀ := ⟨F, hF, h₀F⟩
    exact ⟨i, b, Subtype.ext hb⟩

private theorem nativeGeometricLiftStage_unitsCompatible
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂)
    (hstages : NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ)
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (hr : 3 ≤ Nat.card B₁) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (hdE₁ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E)
      (hdE₂ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E)
      (hdF₁ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k F)
      (hdF₂ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k F),
      let lower := nativeGeometricLiftStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages E hdE₁ hdE₂
      let upper := nativeGeometricLiftStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages F hdF₁ hdF₂
      lower.UnitsCompatible upper := by
  intro originalCoefficient₁ originalCoefficient₂ hdE₁ hdE₂ hdF₁ hdF₂ lower upper
  have : Finite E := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let KE₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).functionField
  let KE₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).functionField
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let pE₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₁ ≫ c₁)))
  let pE₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₂ ≫ c₂)))
  have hbaseE₁ := fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
  have hbaseE₂ := fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
  let LE₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) pE₁ hbaseE₁
  let LE₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) pE₂ hbaseE₂
  let := LE₁.val
  let := LE₂.val
  have := LE₁.property.1
  have := LE₂.property.1
  have := LE₁.property.2.1
  have := LE₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) pE₁ hbaseE₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) pE₂ hbaseE₂
  have := FunctionField.isCurveOver E KE₁
  have := FunctionField.isCurveOver E KE₂
  have := FunctionField.essFiniteType E KE₁
  have := FunctionField.essFiniteType E KE₂
  let mE₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let mE₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  have : Finite F := Module.finite_of_finite k
  have : IsAlgClosure F κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
    constantField_specMap_isFiniteEtale k F
  let KF₁ := (constantBaseChangeCompactification k F (j₁ ≫ c₁)).functionField
  let KF₂ := (constantBaseChangeCompactification k F (j₂ ≫ c₂)).functionField
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let pF₁ := (constantBaseChangeCompactification k F (j₁ ≫ c₁)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k F (j₁ ≫ c₁)))
  let pF₂ := (constantBaseChangeCompactification k F (j₂ ≫ c₂)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k F (j₂ ≫ c₂)))
  have hbaseF₁ := fromSpecStalk_genericPoint_comp_base (jF₁ ≫ cF₁)
  have hbaseF₂ := fromSpecStalk_genericPoint_comp_base (jF₂ ≫ cF₂)
  let LF₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jF₁ ≫ cF₁) pF₁ hbaseF₁
  let LF₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jF₂ ≫ cF₂) pF₂ hbaseF₂
  let := LF₁.val
  let := LF₂.val
  have := LF₁.property.1
  have := LF₂.property.1
  have := LF₁.property.2.1
  have := LF₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jF₁ ≫ cF₁) pF₁ hbaseF₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jF₂ ≫ cF₂) pF₂ hbaseF₂
  have := FunctionField.isCurveOver F KF₁
  have := FunctionField.isCurveOver F KF₂
  have := FunctionField.essFiniteType F KF₁
  have := FunctionField.essFiniteType F KF₂
  let mF₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
  let mF₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  have atE := hstages E hdE₁ hdE₂
  have atF := hstages F hdF₁ hdF₂
  let placesE := atE.choose
  let placesF := atF.choose
  let unitsE := atE.choose_spec.choose
  let unitsF := atF.choose_spec.choose
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
  unfold GeometricLiftStage.UnitsCompatible
  intro u
  let S₁ := rationalPlaceSupport E KE₁
  let S₂ := rationalPlaceSupport E KE₂
  let T₁ := rationalPlaceSupport F KF₁
  let T₂ := rationalPlaceSupport F KF₂
  let a : semilocalUnitsWithDivisorSupport mE₁ S₁ := u
  have native := original_native_rationalSupportSemilocalEquiv_inclusion
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E F hEF τ hr
  unfold NativeRationalSupportSemilocalInclusion RationalSupportSemilocalInclusionAt at native
  have step := native hdE₂ placesE placesF unitsE unitsF a
  let b := step.1.choose
  have hb := step.1.choose_spec.1
  have hε := step.1.choose_spec.2
  have source := constantCoverGeometricSemilocalUnitsMap_of_inclusion
    k κ E F hEF c₁ j₁ M₁ S₁ T₁ a b hb
  have target := constantCoverGeometricSemilocalUnitsMap_of_inclusion
    k κ E F hEF c₂ j₂ M₂ S₂ T₂ (unitsE.equiv a) (unitsF.equiv b) hε
  exact ⟨b, source, target⟩

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
private theorem nativeGeometricLiftStage_placesCompatible
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂)
    (hstages : NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ)
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (hr : 3 ≤ Nat.card B₁) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (hdE₁ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E)
      (hdE₂ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E)
      (hdF₁ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k F)
      (hdF₂ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k F),
      let lower := nativeGeometricLiftStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages E hdE₁ hdE₂
      let upper := nativeGeometricLiftStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages F hdF₁ hdF₂
      lower.PlacesCompatible upper := by
  intro originalCoefficient₁ originalCoefficient₂ hdE₁ hdE₂ hdF₁ hdF₂ lower upper
  have : Finite E := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let KE₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).functionField
  let KE₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).functionField
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let pE₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₁ ≫ c₁)))
  let pE₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₂ ≫ c₂)))
  have hbaseE₁ := fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
  have hbaseE₂ := fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
  let LE₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) pE₁ hbaseE₁
  let LE₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) pE₂ hbaseE₂
  let := LE₁.val
  let := LE₂.val
  have := LE₁.property.1
  have := LE₂.property.1
  have := LE₁.property.2.1
  have := LE₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) pE₁ hbaseE₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) pE₂ hbaseE₂
  have := FunctionField.isCurveOver E KE₁
  have := FunctionField.isCurveOver E KE₂
  have := FunctionField.essFiniteType E KE₁
  have := FunctionField.essFiniteType E KE₂
  let mE₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let mE₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  have : Finite F := Module.finite_of_finite k
  have : IsAlgClosure F κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
    constantField_specMap_isFiniteEtale k F
  let KF₁ := (constantBaseChangeCompactification k F (j₁ ≫ c₁)).functionField
  let KF₂ := (constantBaseChangeCompactification k F (j₂ ≫ c₂)).functionField
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let pF₁ := (constantBaseChangeCompactification k F (j₁ ≫ c₁)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k F (j₁ ≫ c₁)))
  let pF₂ := (constantBaseChangeCompactification k F (j₂ ≫ c₂)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k F (j₂ ≫ c₂)))
  have hbaseF₁ := fromSpecStalk_genericPoint_comp_base (jF₁ ≫ cF₁)
  have hbaseF₂ := fromSpecStalk_genericPoint_comp_base (jF₂ ≫ cF₂)
  let LF₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jF₁ ≫ cF₁) pF₁ hbaseF₁
  let LF₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jF₂ ≫ cF₂) pF₂ hbaseF₂
  let := LF₁.val
  let := LF₂.val
  have := LF₁.property.1
  have := LF₂.property.1
  have := LF₁.property.2.1
  have := LF₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jF₁ ≫ cF₁) pF₁ hbaseF₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jF₂ ≫ cF₂) pF₂ hbaseF₂
  have := FunctionField.isCurveOver F KF₁
  have := FunctionField.isCurveOver F KF₂
  have := FunctionField.essFiniteType F KF₁
  have := FunctionField.essFiniteType F KF₂
  let mF₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
  let mF₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  have atE := hstages E hdE₁ hdE₂
  have atF := hstages F hdF₁ hdF₂
  let placesE := atE.choose
  let placesF := atF.choose
  have hr₂ : 3 ≤ Nat.card B₂ := (Nat.card_congr τ) ▸ hr
  unfold GeometricLiftStage.PlacesCompatible
  intro p
  let P : rationalPlaceSupport E KE₁ := p
  let v := rationalPlacesOfSupport P
  have above := constantCoverSourceTower_existsUnique_rationalPlace_above
    k κ E F hEF c₁ j₁ v.val v.property
  have lift := above.exists
  let w := lift.choose
  have hw := lift.choose_spec.1
  have hwRat := lift.choose_spec.2
  let Q : rationalPlaceSupport F KF₁ := rationalPlacesOfSupport.symm ⟨w, hwRat⟩
  have native := original_native_rationalPlaceEquiv_restrict
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E F hEF τ
  have hdegree := constantCoverSource_boundaryDegree_gt_one k κ F c₂ j₂ hr₂
  have comparison := native placesE placesF hdegree P
  have htransport := comparison Q hw
  have source := constantCoverRationalGeometricPlaceLift_of_restrict
    k κ E F hEF c₁ j₁ v (rationalPlacesOfSupport Q) hw
  have target := constantCoverRationalGeometricPlaceLift_of_restrict
    k κ E F hEF c₂ j₂ (rationalPlacesOfSupport (placesE.equiv P))
    (rationalPlacesOfSupport (placesF.equiv Q)) htransport
  exact ⟨Q, source, target⟩

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- The glued maps retain the original cusp labels and the full comparison
at each actual finite constant stage. -/
private theorem nativeGeometricLiftStages_compare
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂)
    (hstages : NativeRationalSupportSemilocalRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ)
    (E₀ : IntermediateField k κ) [FiniteDimensional k E₀] :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (hd₁ : ∀ v : Place k X₁.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ → v.deg ∣ Module.finrank k E₀)
      (hd₂ : ∀ v : Place k X₂.functionField,
        v ∈ Inertia.openSourceBoundaryPlaces c₂ j₂ → v.deg ∣ Module.finrank k E₀),
      let stages := nativeGeometricLiftStages k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages E₀ hd₁ hd₂
      ∀ (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
        (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
        (∀ i p, v ((stages i).sourcePlace p) = (stages i).targetPlace p) →
        (∀ i a, ε ((stages i).sourceUnit a) = (stages i).targetUnit a) →
        (∀ s, v (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val =
          (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).val) ∧
        NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε E₀ := by
  intro originalCoefficient₁ originalCoefficient₂ D₁ D₂ hd₁ hd₂ stages v ε hPlace hUnit
  constructor
  · intro s
    let i₀ : CofinalConstantStages E₀ := ⟨E₀, inferInstance, le_rfl⟩
    have : Finite E₀ := Module.finite_of_finite k
    have : IsAlgClosure E₀ κ :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E₀⟩
    have : IsSepClosure E₀ κ :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₀ κ⟩
    have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E₀))) :=
      constantField_specMap_isFiniteEtale k E₀
    let K₁ := (constantBaseChangeCompactification k E₀ (j₁ ≫ c₁)).functionField
    let K₂ := (constantBaseChangeCompactification k E₀ (j₂ ≫ c₂)).functionField
    let cE₁ := constantBaseChangeCompactificationStructure k E₀ c₁
    let cE₂ := constantBaseChangeCompactificationStructure k E₀ c₂
    let jE₁ := constantBaseChangeOpen k E₀ c₁ j₁
    let jE₂ := constantBaseChangeOpen k E₀ c₂ j₂
    let := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let p₁ := (constantBaseChangeCompactification k E₀ (j₁ ≫ c₁)).fromSpecStalk
      (genericPoint (constantBaseChangeCompactification k E₀ (j₁ ≫ c₁)))
    let p₂ := (constantBaseChangeCompactification k E₀ (j₂ ≫ c₂)).fromSpecStalk
      (genericPoint (constantBaseChangeCompactification k E₀ (j₂ ≫ c₂)))
    have hbase₁ := fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
    have hbase₂ := fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
    let L₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) p₁ hbase₁
    let L₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) p₂ hbase₂
    let := L₁.val
    let := L₂.val
    have := L₁.property.1
    have := L₂.property.1
    have := L₁.property.2.1
    have := L₂.property.2.1
    have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) p₁ hbase₁
    have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) p₂ hbase₂
    have := FunctionField.isCurveOver E₀ K₁
    have := FunctionField.isCurveOver E₀ K₂
    have := FunctionField.essFiniteType E₀ K₁
    have := FunctionField.essFiniteType E₀ K₂
    let boundary := constantCoverBoundarySupport_of_degree_dvd k κ E₀ c₁ j₁ hd₁
    let W := originalGeometricBoundaryEquiv k κ c₁ j₁ s
    let W' := originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)
    let r := constantCoverGeometricPlaceRestrict k κ E₀ c₁ j₁ W.val
    have hr : r = (boundary.equiv s).val := (boundary.equiv_apply s).symm
    have hdeg : r.deg = 1 := (congrArg (fun P : Place E₀ K₁ => P.deg) hr).trans
      (boundary.degree_one (boundary.equiv s))
    let P : rationalPlaceSupport E₀ K₁ := ⟨r, (mem_rationalPlaceSupport E₀ K₁ r).mpr hdeg⟩
    have stageMatch := hstages E₀ hd₁ hd₂
    let places := stageMatch.choose
    have hlabel := places.cusp s P.property
    let q := rationalPlacesOfSupport P
    let q' := rationalPlacesOfSupport (places.equiv P)
    have hW := constantCoverRationalGeometricPlaceLift_eq k κ E₀ c₁ j₁ q W.val rfl
    have hW' := constantCoverRationalGeometricPlaceLift_eq k κ E₀ c₂ j₂ q' W'.val hlabel.symm
    calc
      v W.val = v (constantCoverRationalGeometricPlaceLift k κ E₀ c₁ j₁ q) :=
        congrArg v hW.symm
      _ = constantCoverRationalGeometricPlaceLift k κ E₀ c₂ j₂ q' := hPlace i₀ P
      _ = W'.val := hW'
  · unfold NativeGeometricSemilocalStageComparison
    intro E finiteE h₀E finiteCarrierE closureE separableE etaleE
      WE₁ WE₂ c₀E₁ c₀E₂ j₀E₁ j₀E₂ coefficientE₁ coefficientE₂
      p₀E₁ p₀E₂ hp₀E₁ hp₀E₂ presentationE₁ presentationE₂
      rationalE₁ rationalE₂ towerE₁ towerE₂ functionFieldE₁ functionFieldE₂
      principalE₁ principalE₂ curveE₁ curveE₂ finiteTypeE₁ finiteTypeE₂
      mE₁ mE₂ TE₁ TE₂ ρE qE₁ qE₂ aE₁ aE₂
    let i : CofinalConstantStages E₀ := ⟨E, finiteE, h₀E⟩
    have stageMatch := hstages E
      (fun P hP => (hd₁ P hP).trans (IntermediateField.finrank_dvd_of_le_right h₀E))
      (fun P hP => (hd₂ P hP).trans (IntermediateField.finrank_dvd_of_le_right h₀E))
    let places := stageMatch.choose
    let units := stageMatch.choose_spec.choose
    refine ⟨places.equiv, places.zero_iff, units.equiv, places.frobenius, ?_, ?_,
      units.artin, units.order, stageMatch.choose_spec.choose_spec⟩
    · intro P
      exact hPlace i P
    · intro a
      exact hUnit i a

/-- The geometric lift of a rational place evaluates the image of a native
function through its actual valuation and residue. -/
private theorem constantCoverRationalGeometricPlaceLift_evaluate
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E : IntermediateField k κ) [FiniteDimensional k E]
    [IsAlgClosure E κ] [IsSepClosure E κ] [IsFiniteEtale (Spec.algebraMap k E)]
    {C X : Scheme} [IsIntegral C] [IsNormalIntegral C] [IsIntegral X] [IsNormalIntegral X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] [GeometricallyConnected c]
    (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)] :
    have _ : Finite E := Module.finite_of_finite k
    let KE := (constantBaseChangeCompactification k E (j ≫ c)).functionField
    let cE := constantBaseChangeCompactificationStructure k E c
    let jE := constantBaseChangeOpen k E c j
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let β := constantCoverGeometricFunctionFieldMap k κ E c j
    ∀ (v : {v : Place E KE // v.IsRational}) (x : KE),
      let W := constantCoverRationalGeometricPlaceLift k κ E c j v
      W.ord (β x) = v.val.ord x ∧ (W.HasValue (β x) 1 ↔ v.val.HasValue x 1) := by
  intro finiteE KE cE jE coefficient β v x W
  have h := constantCoverRationalGeometricPlaceLift_restrict k κ E c j v
  exact ⟨(constantCoverGeometricFunctionFieldMap_order k κ E c j W x).trans
      (congrArg (fun z : Place E KE => z.ord x) h),
    (constantCoverGeometricFunctionFieldMap_hasValue_one k κ E c j W x).trans
      (Iff.of_eq (congrArg (fun z : Place E KE => z.HasValue x 1) h))⟩

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- Test the order and residue of a geometric unit at one constant stage
where both the unit and the chosen place have rational support. -/
private theorem geometricSemilocal_order_residue_of_stages
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (E₀ : IntermediateField k κ) [FiniteDimensional k E₀] :
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
      NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε E₀ →
      ∀ (W : Place κ (Y₁).functionField) (a : semilocalUnits D₁),
        (v W).ord ((ε a).val : (Y₂).functionField) = W.ord (a.val : (Y₁).functionField) ∧
        (W ∈ D₁ → (W.HasValue (a.val : (Y₁).functionField) 1 ↔
          (v W).HasValue ((ε a).val : (Y₂).functionField) 1)) := by
  intro D₁ D₂ ε hStages W a
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
  have : IsAlgClosure E₀ κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E₀⟩
  have : IsSepClosure E₀ κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₀ κ⟩
  have : IsFiniteEtale (Spec.algebraMap k E₀) := constantField_specMap_isFiniteEtale k E₀
  obtain ⟨E, hE, hRational⟩ := TameGenericMarking.exists_constantCover_rationalPlace
    k κ E₀ c₁ j₁ M₁ W
  have : FiniteDimensional k E := hE
  obtain ⟨h₀E, hrat⟩ := hRational
  have : IsAlgClosure E κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  obtain ⟨F, hF, hLiftUnit⟩ :=
    TameGenericMarking.exists_constantCover_rationalSupport_semilocalUnit k κ E c₁ j₁ M₁ a
  have : FiniteDimensional k F := hF
  obtain ⟨hEF, _, u, hu⟩ := hLiftUnit
  have : Finite F := Module.finite_of_finite k
  have : IsAlgClosure F κ := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have : IsFiniteEtale (Spec.algebraMap k F) := constantField_specMap_isFiniteEtale k F
  have hratF := constantCoverGeometricPlaceRestrict_isRational_mono
    k κ E c₁ j₁ F hEF W hrat
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let K₁ := (constantBaseChangeCompactification k F (j₁ ≫ c₁)).functionField
  let K₂ := (constantBaseChangeCompactification k F (j₂ ≫ c₂)).functionField
  let := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let Z₁ := constantBaseChangeCompactification k F (j₁ ≫ c₁)
  let Z₂ := constantBaseChangeCompactification k F (j₂ ≫ c₂)
  let p₁ := Z₁.fromSpecStalk (genericPoint Z₁)
  let p₂ := Z₂.fromSpecStalk (genericPoint Z₂)
  have hbase₁ := fromSpecStalk_genericPoint_comp_base (jF₁ ≫ cF₁)
  have hbase₂ := fromSpecStalk_genericPoint_comp_base (jF₂ ≫ cF₂)
  let a₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jF₁ ≫ cF₁) p₁ hbase₁
  let a₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jF₂ ≫ cF₂) p₂ hbase₂
  let := a₁.val
  let := a₂.val
  have := a₁.property.1
  have := a₂.property.1
  have := a₁.property.2.1
  have := a₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jF₁ ≫ cF₁) p₁ hbase₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jF₂ ≫ cF₂) p₂ hbase₂
  have := FunctionField.isCurveOver F K₁
  have := FunctionField.isCurveOver F K₂
  have := FunctionField.essFiniteType F K₁
  have := FunctionField.essFiniteType F K₂
  let m₁ := Inertia.openSourceBoundaryModulus cF₁ jF₁
  let m₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  let T₁ := rationalPlaceSupport F K₁
  let T₂ := rationalPlaceSupport F K₂
  have hstage := hStages F (h₀E.trans hEF)
  obtain ⟨e, hz, η, _, hv, hε, _, hord, hvalue⟩ := hstage
  let P : T₁ := rationalPlacesOfSupport.symm
    ⟨constantCoverGeometricPlaceRestrict k κ F c₁ j₁ W, hratF⟩
  let q₁ := rationalPlacesOfSupport P
  let q₂ := rationalPlacesOfSupport (e P)
  let W₁ := constantCoverRationalGeometricPlaceLift k κ F c₁ j₁ q₁
  let W₂ := constantCoverRationalGeometricPlaceLift k κ F c₂ j₂ q₂
  have hw₁ : W₁ = W := constantCoverRationalGeometricPlaceLift_eq k κ F c₁ j₁ q₁ W rfl
  have hw₂ : W₂ = v W := (hv P).symm.trans (congrArg v hw₁)
  have evaluation₁ := constantCoverRationalGeometricPlaceLift_evaluate
    k κ F c₁ j₁ q₁ (u.val : K₁)
  have evaluation₂ := constantCoverRationalGeometricPlaceLift_evaluate
    k κ F c₂ j₂ q₂ ((η u).val : K₂)
  let G₁ := TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ F c₁ j₁ M₁ T₁
  let G₂ := TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ F c₂ j₂ M₂ T₂
  have hu₁ : G₁ u = a := Subtype.ext hu
  have hu₂ : G₂ (η u) = ε a := (hε u).symm.trans (congrArg ε hu₁)
  let β₁ := constantCoverGeometricFunctionFieldMap k κ F c₁ j₁
  let β₂ := constantCoverGeometricFunctionFieldMap k κ F c₂ j₂
  constructor
  · rw [← hw₂, ← hw₁, ← hu₂, ← hu₁]
    change W₂.ord (β₂ ((η u).val : K₂)) = W₁.ord (β₁ (u.val : K₁))
    exact evaluation₂.1.trans ((hord u P).trans evaluation₁.1.symm)
  · intro hW
    have hb := (TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
      k κ F c₁ j₁ M₁ W).mpr hW
    have hm₁ : m₁ P.val = 1 :=
      (Inertia.openSourceBoundaryModulus_eq_one_iff cF₁ jF₁ _).mpr hb
    have hm₂ : m₂ (e P).val = 1 := by
      have hle : m₂ (e P).val ≤ 1 := Inertia.openSourceBoundaryModulus_le_one cF₂ jF₂ (e P).val
      have hne : m₂ (e P).val ≠ 0 := fun h => Nat.one_ne_zero (hm₁.symm.trans ((hz P).mpr h))
      omega
    rw [← hw₂, ← hw₁, ← hu₂, ← hu₁]
    change W₁.HasValue (β₁ (u.val : K₁)) 1 ↔ W₂.HasValue (β₂ ((η u).val : K₂)) 1
    exact evaluation₁.2.trans ((hvalue u P hm₁ hm₂).trans evaluation₂.2.symm)

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- On an interior geometric place, the cofinal comparisons agree with
the original action on rational points at a stage where the place is rational. -/
private theorem geometricPlaceEquiv_coefficient_of_stages
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr₁ : 3 ≤ Nat.card B₁) (hr₂ : 3 ≤ Nat.card B₂)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (vG : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (E₀ : IntermediateField k κ) [FiniteDimensional k E₀] :
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∀ (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
      NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ vG ε E₀ →
      ∀ (γ : Gal(κ/k)) (W : Place κ (Y₁).functionField), W ∉ D₁ →
        vG (coefficientBaseChangePlaceEquiv k κ (j₁ ≫ c₁) γ
          (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁ ≫
            Limits.pullback.fst (Spec.algebraMap k κ) c₁)
          (originalGeometricOpen_structure k κ c₁ j₁) W) =
        coefficientBaseChangePlaceEquiv k κ (j₂ ≫ c₂) γ
          (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂ ≫
            Limits.pullback.fst (Spec.algebraMap k κ) c₂)
          (originalGeometricOpen_structure k κ c₂ j₂) (vG W) := by
  intro D₁ D₂ ε hStages γ W hW
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  have : IsAlgClosure E₀ κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E₀⟩
  have : IsSepClosure E₀ κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₀ κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E₀))) :=
    constantField_specMap_isFiniteEtale k E₀
  obtain ⟨E, hE, hRational⟩ := TameGenericMarking.exists_constantCover_rationalPlace
    k κ E₀ c₁ j₁ M₁ W
  have : FiniteDimensional k E := hE
  obtain ⟨h₀E, hrat⟩ := hRational
  have : Finite E := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let K₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).functionField
  let K₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).functionField
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let p₁ := (constantBaseChangeCompactification k E (j₁ ≫ c₁)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₁ ≫ c₁)))
  let p₂ := (constantBaseChangeCompactification k E (j₂ ≫ c₂)).fromSpecStalk
    (genericPoint (constantBaseChangeCompactification k E (j₂ ≫ c₂)))
  have hbase₁ := fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
  have hbase₂ := fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
  let L₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) p₁ hbase₁
  let L₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) p₂ hbase₂
  let := L₁.val
  let := L₂.val
  have := L₁.property.1
  have := L₂.property.1
  have := L₁.property.2.1
  have := L₂.property.2.1
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) p₁ hbase₁
  have := CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) p₂ hbase₂
  have := FunctionField.isCurveOver E K₁
  have := FunctionField.isCurveOver E K₂
  have := FunctionField.essFiniteType E K₁
  have := FunctionField.essFiniteType E K₂
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let T₁ := rationalPlaceSupport E K₁
  have stage := hStages E h₀E
  obtain ⟨e, hz, _, hfrob, hvG', _, _⟩ := stage
  let r := constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W
  have hzero : m₁ r = 0 :=
    (Inertia.openSourceBoundaryModulus_eq_zero_iff cE₁ jE₁ r).mpr
      (fun hb => hW ((TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
        k κ E c₁ j₁ M₁ W).mp hb))
  let A₁ := Inertia.rationalPointEquivDegreeOneInteriorPlace cE₁ jE₁
  let A₂ := Inertia.rationalPointEquivDegreeOneInteriorPlace cE₂ jE₂
  obtain ⟨ℓ, hℓ, hℓprime, hℓunit⟩ := hprime
  have : Fact ℓ.Prime := ⟨hℓprime⟩
  have hℓp : ℓ ≠ ringChar k := by
    intro h
    exact hℓunit.ne_zero
      ((congrArg (fun n : ℕ => (n : k)) h).trans (CharP.cast_eq_zero k (ringChar k)))
  let hpoints := existsUnique_constantCoverRayRationalPointEquiv
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ hr₁ hr₂
    ℓ (ringChar k) hℓ hℓp
  let eP := hpoints.exists.choose
  let Q₁ := fun p => constantCoverRationalGeometricPlaceLift k κ E c₁ j₁
    ⟨(A₁ p).val, (A₁ p).val.isRational_iff_deg_eq_one.mpr (A₁ p).property.2⟩
  let Q₂ := fun p => constantCoverRationalGeometricPlaceLift k κ E c₂ j₂
    ⟨(A₂ p).val, (A₂ p).val.isRational_iff_deg_eq_one.mpr (A₂ p).property.2⟩
  have hlift (p) : vG (Q₁ p) = Q₂ (eP p) := by
    let R : T₁ := ⟨(A₁ p).val,
      (mem_rationalPlaceSupport E K₁ _).mpr (A₁ p).property.2⟩
    have heR : (e R).val = (A₂ (eP p)).val := by
      apply eq_of_arithmeticRayFrobenius_eq_of_support_degree m₂
        (e R).val (A₂ (eP p)).val
        ((hz R).mp (A₁ p).property.1) (A₂ (eP p)).property.1
      · rw [(A₂ (eP p)).property.2]
        exact constantCoverSource_boundaryDegree_gt_one k κ E c₂ j₂ hr₂
      · exact (hfrob R (A₁ p).property.1).symm.trans
          (hpoints.exists.choose_spec p).symm
    have hR := hvG' R
    have hratR : (e R).val.IsRational :=
      (e R).val.isRational_iff_deg_eq_one.mpr
        ((mem_rationalPlaceSupport E K₂ _).mp (e R).property)
    change vG (Q₁ p) = constantCoverRationalGeometricPlaceLift k κ E c₂ j₂
      ⟨(e R).val, hratR⟩ at hR
    have hv : (⟨(e R).val, hratR⟩ : {v : Place E K₂ // v.IsRational}) =
        ⟨(A₂ (eP p)).val,
          (A₂ (eP p)).val.isRational_iff_deg_eq_one.mpr (A₂ (eP p)).property.2⟩ :=
      Subtype.ext heR
    exact hR.trans (congrArg
      (constantCoverRationalGeometricPlaceLift k κ E c₂ j₂) hv)
  let p := A₁.symm ⟨r, hzero, r.isRational_iff_deg_eq_one.mp hrat⟩
  have hp : Q₁ p = W := by
    change constantCoverRationalGeometricPlaceLift k κ E c₁ j₁
      ⟨(A₁ (A₁.symm _)).val, _⟩ = W
    rw [A₁.apply_symm_apply]
    exact constantCoverRationalGeometricPlaceLift_eq k κ E c₁ j₁ _ W rfl
  let θ₁ := constantCoverCoefficientRationalPoint k κ E c₁ j₁
    (γ.restrictNormal E)
  let θ₂ := constantCoverCoefficientRationalPoint k κ E c₂ j₂
    (γ.restrictNormal E)
  have hθ : eP (θ₁ p) = θ₂ (eP p) :=
    constantCoverRayRationalPointEquiv_coefficient
      k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ hr₁ hr₂
      ℓ (ringChar k) hℓ hℓp γ p
  have hQ₁ := constantCoverRationalGeometricPlaceLift_coefficientAction
    k κ E c₁ j₁ γ p
  have hQ₂ := constantCoverRationalGeometricPlaceLift_coefficientAction
    k κ E c₂ j₂ γ (eP p)
  rw [← hp, ← hQ₁, hlift (θ₁ p), hθ, hlift p]
  exact hQ₂

/-- Glue the place and unit correspondences using the actual transition maps
and retain the comparisons at each stage for the global properties. -/
private theorem exists_geometricSemilocalStageComparison
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let _ : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
    let _ : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∃ (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
      (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
      (∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s) ∧
      (∀ s, v (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val =
        (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).val) ∧
      ∃ (E₀ : IntermediateField k κ) (_ : FiniteDimensional k E₀),
        NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε E₀ := by
  intro originalCoefficient₁ originalCoefficient₂ action₁ action₂ D₁ D₂
  classical
  obtain ⟨τ, hτ, hstages⟩ := exists_original_native_rationalSupportSemilocalEquiv
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  obtain ⟨E₀, hfinite₀, _, hd₀₁, hd₀₂⟩ := exists_native_boundarySplitConstantStage
    k κ c₁ c₂ j₁ j₂ (⊥ : IntermediateField k κ)
  have : FiniteDimensional k E₀ := hfinite₀
  let stage := nativeGeometricLiftStages k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages E₀ hd₀₁ hd₀₂
  let leStage (i j : CofinalConstantStages E₀) := i.val ≤ j.val
  have hupper (i j : CofinalConstantStages E₀) : ∃ t, leStage i t ∧ leStage j t := by
    have : FiniteDimensional k i.val := i.property.1
    have : FiniteDimensional k j.val := j.property.1
    refine ⟨⟨i.val ⊔ j.val, inferInstance, i.property.2.trans le_sup_left⟩,
      le_sup_left, le_sup_right⟩
  have hd₁ (i : CofinalConstantStages E₀) (P : Place k X₁.functionField)
      (hP : P ∈ Inertia.openSourceBoundaryPlaces c₁ j₁) : P.deg ∣ Module.finrank k i.val := by
    have : FiniteDimensional k i.val := i.property.1
    exact (hd₀₁ P hP).trans (IntermediateField.finrank_dvd_of_le_right i.property.2)
  have hd₂ (i : CofinalConstantStages E₀) (P : Place k X₂.functionField)
      (hP : P ∈ Inertia.openSourceBoundaryPlaces c₂ j₂) : P.deg ∣ Module.finrank k i.val := by
    have : FiniteDimensional k i.val := i.property.1
    exact (hd₀₂ P hP).trans (IntermediateField.finrank_dvd_of_le_right i.property.2)
  have hInjective (i : CofinalConstantStages E₀) : (stage i).MapsInjective := by
    have : FiniteDimensional k i.val := i.property.1
    exact nativeGeometricLiftStage_injective k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages
      i.val (hd₁ i) (hd₂ i)
  have hCompatibility (i j : CofinalConstantStages E₀) (hij : leStage i j) :
      (stage i).PlacesCompatible (stage j) ∧ (stage i).UnitsCompatible (stage j) := by
    have : FiniteDimensional k i.val := i.property.1
    have : FiniteDimensional k j.val := j.property.1
    exact ⟨nativeGeometricLiftStage_placesCompatible k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages
        i.val j.val hij hr (hd₁ i) (hd₂ i) (hd₁ j) (hd₂ j),
      nativeGeometricLiftStage_unitsCompatible k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages
        i.val j.val hij hr (hd₁ i) (hd₂ i) (hd₁ j) (hd₂ j)⟩
  have hCover := nativeGeometricLiftStages_cover k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ hstages
    E₀ hd₀₁ hd₀₂
  obtain ⟨v, ε, hv, hε⟩ := exists_equivalences_of_geometricLiftStages leStage stage
    hupper hCompatibility hInjective hCover
  obtain ⟨hcusp, hCompare⟩ := nativeGeometricLiftStages_compare k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
    τ hstages E₀ hd₀₁ hd₀₂ v ε hv hε
  exact ⟨τ, v, ε, hτ, hcusp, E₀, hfinite₀, hCompare⟩

/-- The same original marked mixed isomorphism gives an equivalence of
all original geometric places and of the actual geometric semilocal units.
Both maps are glued from the literal native finite constant stages. Their
common-stage equality is proved from the original Artin transfer squares,
so no choice of a finite field, point lift, or supported representative can
change their values. -/
theorem exists_original_geometric_semilocalEquiv_of_marked
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let _ : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
    let _ : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∃ (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
      (ε : semilocalUnits D₁ ≃* semilocalUnits D₂),
      (∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s) ∧
      (∀ s, v (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val =
        (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).val) ∧
      (∀ W a, (v W).ord ((ε a).val : (Y₂).functionField) =
        W.ord (a.val : (Y₁).functionField)) ∧
      (∀ W ∈ D₁, ∀ a : semilocalUnits D₁,
        W.HasValue (a.val : (Y₁).functionField) 1 ↔
          (v W).HasValue ((ε a).val : (Y₂).functionField) 1) ∧
      (∀ (γ : Gal(κ/k)) (W : Place κ (Y₁).functionField), W ∉ D₁ →
        v (coefficientBaseChangePlaceEquiv k κ (j₁ ≫ c₁) γ
          (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁ ≫
            Limits.pullback.fst (Spec.algebraMap k κ) c₁)
          (originalGeometricOpen_structure k κ c₁ j₁) W) =
        coefficientBaseChangePlaceEquiv k κ (j₂ ≫ c₂) γ
          (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂ ≫
            Limits.pullback.fst (Spec.algebraMap k κ) c₂)
          (originalGeometricOpen_structure k κ c₂ j₂) (v W)) ∧
      ∃ (E₀ : IntermediateField k κ) (_ : FiniteDimensional k E₀),
        NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε E₀ := by
  intro originalCoefficient₁ originalCoefficient₂ action₁ action₂ D₁ D₂
  obtain ⟨τ, v, ε, hτ, hcusp, E₀, hfinite, hStages⟩ :=
    exists_geometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  have : FiniteDimensional k E₀ := hfinite
  have horders := geometricSemilocal_order_residue_of_stages
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E₀ ε hStages
  have hr₂ : 3 ≤ Nat.card B₂ := (Nat.card_congr τ) ▸ hr
  have hcoeff := geometricPlaceEquiv_coefficient_of_stages
    k κ c₁ c₂ j₁ j₂ sigma hprime hr hr₂ Φ hΦ v E₀ ε hStages
  exact ⟨τ, v, ε, hτ, hcusp, (fun W a => (horders W a).1),
    (fun W hW a => (horders W a).2 hW), hcoeff, E₀, hfinite, hStages⟩

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
