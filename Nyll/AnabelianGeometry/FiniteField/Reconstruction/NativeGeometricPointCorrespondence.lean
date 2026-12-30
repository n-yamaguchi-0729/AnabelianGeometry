/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricSemilocalEquivalence
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel
public import Nyll.ProCGroups.GroupTheory.EquivalenceOfSurjectiveFamilies

/-! # Point correspondences from the finite semilocal comparisons -/

public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

section FiniteOpenPoints

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  [IsFiniteEtale (Spec.algebraMap k E)]
  {C X : Scheme.{u}} (c : C ⟶ Spec (.of k)) (j : X ⟶ C)

local notation "PType" =>
  {P : Spec (CommRingCat.of E) ⟶ constantBaseChangeCompactification k E (j ≫ c) //
    P ≫ (constantBaseChangeOpen k E c j ≫ constantBaseChangeCompactificationStructure k E c)
      = 𝟙 _}

/-- The finite rational points of the native cover are the original open
points over the same coefficient field, in both directions. -/
@[expose]
noncomputable def constantCoverRationalPointOfOriginalEquiv :
    (Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c)) ≃ PType :=
  Equiv.ofBijective (constantCoverRationalPointOfOriginal c j) (by
    constructor
    · intro P Q h
      apply Over.OverMorphism.ext
      exact (constantCoverRationalPointOfOriginal_comp c j P).symm.trans
        ((congrArg (fun t : PType => t.val ≫ pullback.snd (Spec.algebraMap k E) (j ≫ c)) h).trans
          (constantCoverRationalPointOfOriginal_comp c j Q))
    · intro P
      let s := (originalConstantFieldCover k E).hom
      let f := j ≫ c
      let r := pullback.snd s f
      let l := pullback.fst s f
      have h : P.val ≫ l = 𝟙 _ :=
        (congrArg (P.val ≫ ·) (constantBaseChangeOpen_structure k E c j)).symm.trans P.property
      have hw : (P.val ≫ r) ≫ f = s :=
        (Category.assoc P.val r f).trans
          ((congrArg (P.val ≫ ·) pullback.condition.symm).trans
            ((Category.assoc P.val l s).symm.trans
              ((congrArg (· ≫ s) h).trans (Category.id_comp s))))
      let Q : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c) := Over.homMk (P.val ≫ r) hw
      refine ⟨Q, Subtype.ext ?_⟩
      let P' := constantCoverRationalPointOfOriginal c j Q
      change (P'.val : Spec (.of E) ⟶ Limits.pullback s f) = P.val
      apply pullback.hom_ext
      · change P'.val ≫ l = P.val ≫ l
        exact ((congrArg (P'.val ≫ ·) (constantBaseChangeOpen_structure k E c j)).symm.trans
          P'.property).trans h.symm
      · change P'.val ≫ r = P.val ≫ r
        exact constantCoverRationalPointOfOriginal_comp c j Q)

end FiniteOpenPoints

section CofinalOpenPointEquiv

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [Algebra.IsAlgebraic k κ]
  {X₁ X₂ : Scheme.{u}} (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [LocallyOfFinitePresentation c₁] [LocallyOfFinitePresentation c₂]
  (B : IntermediateField k κ) [FiniteDimensional k B]

local notation "P1" => (Over.mk (Spec.algebraMap k κ) ⟶ Over.mk c₁)
local notation "P2" => (Over.mk (Spec.algebraMap k κ) ⟶ Over.mk c₂)

/-- Finite-stage point equivalences with a common injective comparison
determine a unique equivalence of the original geometric points. -/
theorem existsUnique_openPointEquiv_of_cofinalPlaces {V₁ V₂ : Type u}
    (p₁ : P1 → V₁) (p₂ : P2 → V₂)
    (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂) (v : V₁ ≃ V₂)
    (u : ∀ (E : IntermediateField k κ), FiniteDimensional k E → B ≤ E →
      (Over.mk (Spec.algebraMap k E) ⟶ Over.mk c₁) ≃
        (Over.mk (Spec.algebraMap k E) ⟶ Over.mk c₂))
    (hu : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E)
      (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk c₁),
      v (p₁ (intermediateFieldPointMap E ≫ P)) =
        p₂ (intermediateFieldPointMap E ≫ u E hE hBE P)) :
    ∃! w : P1 ≃ P2,
      ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E)
        (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk c₁),
      w (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ u E hE hBE P := by
  let I := {E : IntermediateField k κ // FiniteDimensional k E ∧ B ≤ E}
  let A (i : I) := Over.mk (Spec.algebraMap k i.val) ⟶ Over.mk c₁
  let l : (Σ i, A i) → P1 := fun a => intermediateFieldPointMap a.1.val ≫ a.2
  let r : (Σ i, A i) → P2 := fun a =>
    intermediateFieldPointMap a.1.val ≫ u a.1.val a.1.property.1 a.1.property.2 a.2
  have hl : Function.Surjective l := by
    intro P
    obtain ⟨E, hE, hBE, P', _, hP', _⟩ :=
      exists_finiteIntermediateField_point_pair_above c₁ B P P
    exact ⟨⟨⟨E, hE, hBE⟩, P'⟩, hP'⟩
  have hr : Function.Surjective r := by
    intro Q
    obtain ⟨E, hE, hBE, Q', _, hQ', _⟩ :=
      exists_finiteIntermediateField_point_pair_above c₂ B Q Q
    let i : I := ⟨E, hE, hBE⟩
    let P := (u E hE hBE).symm Q'
    exact ⟨⟨i, P⟩, (congrArg (intermediateFieldPointMap E ≫ ·)
      ((u E hE hBE).apply_symm_apply Q')).trans hQ'⟩
  have hh (a : Σ i, A i) : v (p₁ (l a)) = p₂ (r a) :=
    hu a.1.val a.1.property.1 a.1.property.2 a.2
  have hfiber (a b : Σ i, A i) : l a = l b ↔ r a = r b := by
    constructor
    · intro h
      exact hp₂ ((hh a).symm.trans ((congrArg (fun x => v (p₁ x)) h).trans (hh b)))
    · intro h
      exact hp₁ (v.injective ((hh a).trans ((congrArg p₂ h).trans (hh b).symm)))
  obtain ⟨w, hw, hwuniq⟩ := Equiv.existsUnique_of_surjective_fiber_iff l r hl hr hfiber
  exact ⟨w, fun E hE hBE P => hw ⟨⟨E, hE, hBE⟩, P⟩,
    fun w' h => hwuniq w' (fun a => h a.1.val a.1.property.1 a.1.property.2 a.2)⟩

end CofinalOpenPointEquiv

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral X₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁]
  [IsIntegral C₂] [IsNormalIntegral C₂] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂]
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

private def interiorSupportEquiv {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [IsCurveOver k K] [Algebra.EssFiniteType k K]
    (m : FunctionField.RayClass.Modulus k K) :
    {v : Place k K // m v = 0 ∧ v.deg = 1} ≃
      {v : rationalPlaceSupport k K // m v.val = 0} where
  toFun v := ⟨⟨v.val, (mem_rationalPlaceSupport k K _).mpr v.property.2⟩, v.property.1⟩
  invFun v := ⟨v.val.val, v.property, (mem_rationalPlaceSupport k K _).mp v.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (sigma : Set ℕ)

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁
        (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂
        (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁
      (Scheme.genericExtensionMorphism X₁ (SeparableClosure X₁.functionField))
    let t₂ := tameArithmeticProjection k κ c₂ j₂
      (Scheme.genericExtensionMorphism X₂ (SeparableClosure X₂.functionField))
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)

variable
  (v : Place κ (Scheme.functionField (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))) ≃
       Place κ (Scheme.functionField (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))))
  (ε :
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    semilocalUnits D₁ ≃* semilocalUnits D₂)
  (B : IntermediateField k κ)

/-- Native point correspondences with their Frobenius and geometric-place formulas. -/
@[expose]
def NativeGeometricPointStageComparison
    (E : IntermediateField k κ) [FiniteDimensional k E] : Prop :=
    let _ : Finite E := Module.finite_of_finite k
    let _ : IsAlgClosure E κ :=
      ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
    let _ : IsSepClosure E κ :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
    let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    let cE₁ := constantBaseChangeCompactificationStructure k E c₁
    let cE₂ := constantBaseChangeCompactificationStructure k E c₂
    let jE₁ := constantBaseChangeOpen k E c₁ j₁
    let jE₂ := constantBaseChangeOpen k E c₂ j₂
    let Z₁ := constantBaseChangeCompactification k E (j₁ ≫ c₁)
    let Z₂ := constantBaseChangeCompactification k E (j₂ ≫ c₂)
    let _ : Algebra E Z₁.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E Z₂.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let p₁ := Z₁.fromSpecStalk (genericPoint Z₁)
    let p₂ := Z₂.fromSpecStalk (genericPoint Z₂)
    let hp₁ := fromSpecStalk_genericPoint_comp_base (jE₁ ≫ cE₁)
    let hp₂ := fromSpecStalk_genericPoint_comp_base (jE₂ ≫ cE₂)
    let R₁ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₁ ≫ cE₁) p₁ hp₁
    let R₂ := CurveModel.genericFieldSourceRatFuncAlgebra (jE₂ ≫ cE₂) p₂ hp₂
    let _ : Algebra (RatFunc E) Z₁.functionField := R₁.val
    let _ : Algebra (RatFunc E) Z₂.functionField := R₂.val
    let _ : IsScalarTower E (RatFunc E) Z₁.functionField := R₁.property.1
    let _ : IsScalarTower E (RatFunc E) Z₂.functionField := R₂.property.1
    let _ : FunctionField E Z₁.functionField := R₁.property.2.1
    let _ : FunctionField E Z₂.functionField := R₂.property.2.1
    let _ : HasPrincipalDivisors E Z₁.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₁ ≫ cE₁) p₁ hp₁
    let _ : HasPrincipalDivisors E Z₂.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jE₂ ≫ cE₂) p₂ hp₂
    let P₁ := {P : Spec (.of E) ⟶ Z₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _}
    let P₂ := {P : Spec (.of E) ⟶ Z₂ // P ≫ (jE₂ ≫ cE₂) = 𝟙 _}
    let A₁ := Inertia.rationalPointEquivDegreeOneInteriorPlace cE₁ jE₁
    let A₂ := Inertia.rationalPointEquivDegreeOneInteriorPlace cE₂ jE₂
    let L₁ := fun P : P₁ => constantCoverRationalGeometricPlaceLift k κ E c₁ j₁
      ⟨(A₁ P).val, (A₁ P).val.isRational_iff_deg_eq_one.mpr (A₁ P).property.2⟩
    let L₂ := fun P : P₂ => constantCoverRationalGeometricPlaceLift k κ E c₂ j₂
      ⟨(A₂ P).val, (A₂ P).val.isRational_iff_deg_eq_one.mpr (A₂ P).property.2⟩
    ∃ u : P₁ ≃ P₂,
      (∀ P, rationalPointRayFrobenius cE₂ jE₂ (u P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P)) ∧
      (∀ P, v (L₁ P) = L₂ (u P))

/-- Restrict the marked semilocal comparison to actual open-curve points. -/
theorem exists_nativeRationalPointEquiv_of_geometricSemilocalStage
    (hStages : NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε B)
    (E : IntermediateField k κ) [FiniteDimensional k E] (hBE : B ≤ E) :
    NativeGeometricPointStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E := by
  unfold NativeGeometricPointStageComparison
  intro finiteE closureE sepE etaleE cE₁ cE₂ jE₁ jE₂ Z₁ Z₂ coeff₁ coeff₂
    p₁ p₂ hp₁ hp₂ R₁ R₂ alg₁ alg₂ tower₁ tower₂ fun₁ fun₂ prin₁ prin₂ P₁ P₂ A₁ A₂ L₁ L₂
  have : IsCurveOver E Z₁.functionField := FunctionField.isCurveOver E Z₁.functionField
  have : IsCurveOver E Z₂.functionField := FunctionField.isCurveOver E Z₂.functionField
  have : Algebra.EssFiniteType E Z₁.functionField := FunctionField.essFiniteType E Z₁.functionField
  have : Algebra.EssFiniteType E Z₂.functionField := FunctionField.essFiniteType E Z₂.functionField
  obtain ⟨e, hz, _η, hf, hg, _⟩ := hStages E hBE
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let T₁ := rationalPlaceSupport E Z₁.functionField
  let T₂ := rationalPlaceSupport E Z₂.functionField
  let A := A₁.trans (interiorSupportEquiv m₁)
  let B' := A₂.trans (interiorSupportEquiv m₂)
  let e' := e.subtypeEquiv (p := fun P : T₁ => m₁ P.val = 0)
    (q := fun P : T₂ => m₂ P.val = 0) hz
  let u := A.trans (e'.trans B'.symm)
  have hu (P : P₁) : B' (u P) = e' (A P) := B'.apply_symm_apply _
  refine ⟨u, ?_, ?_⟩
  · intro P
    have hF := (hf (A P).val (A P).property).symm
    have h' := congrArg (fun x : {x : T₂ // m₂ x.val = 0} => arithmeticRayFrobenius
      m₂ x.val.val x.property) (hu P)
    exact h'.trans hF
  · intro P
    have hL := hg (A P).val
    have h' := congrArg (fun x : {x : T₂ // m₂ x.val = 0} =>
      constantCoverRationalGeometricPlaceLift k κ E c₂ j₂
      ⟨x.val.val, x.val.val.isRational_iff_deg_eq_one.mpr
        ((mem_rationalPlaceSupport E Z₂.functionField _).mp x.val.property)⟩) (hu P)
    exact hL.trans h'.symm

end EtaleFundamentalGroups.Tame
