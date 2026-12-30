/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeGeometricPointCorrespondence

/-! # The original geometric point correspondence from cofinal finite stages -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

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

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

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
  (B : IntermediateField k κ)

private theorem constantCoverRationalPointOfOriginal_geomProjection
    {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    (E : IntermediateField k κ) [IsFiniteEtale (Spec.algebraMap k E)]
    {C X : Scheme} (c : C ⟶ Spec (.of k)) (j : X ⟶ C)
    (P : Over.mk (Spec.algebraMap k E) ⟶ Over.mk (j ≫ c)) :
    Spec.algebraMap E κ ≫ (constantCoverRationalPointOfOriginal c j P).val ≫
      Limits.pullback.snd (Spec.algebraMap k E) (j ≫ c) = (intermediateFieldPointMap E ≫ P).left :=
  congrArg (Spec.algebraMap E κ ≫ ·) (constantCoverRationalPointOfOriginal_comp c j P)

variable {degree₂ : ℕ} (D₂ : RelEffCartierDiv c₂ degree₂ (𝟙 (Spec (.of k))))
  (hD₂ : let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)

omit [IsAlgClosed κ] in
/-- The same place correspondence induces actual geometric points with
the marked finite-stage Frobenius correspondence on the original open curves. -/
theorem exists_originalMarkedPointCorrespondence_of_cofinalPlaces
    [FiniteDimensional k B]
    (hStages : ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E), B ≤ E →
      let _ : FiniteDimensional k E := hE
      NativeGeometricPointStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E) :
    ∃ w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂),
      ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E), B ≤ E →
      let _ : FiniteDimensional k E := hE
      originalMarkedPointCorrespondenceAtStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₂ hD₂ E w := by
  let Q₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁ ≫
    Limits.pullback.fst (Spec.algebraMap k κ) c₁
  let Q₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂ ≫
    Limits.pullback.fst (Spec.algebraMap k κ) c₂
  let p₁ := originalGeometricRationalPointPlace (j₁ ≫ c₁) Q₁
    (originalGeometricOpen_structure k κ c₁ j₁)
  let p₂ := originalGeometricRationalPointPlace (j₂ ≫ c₂) Q₂
    (originalGeometricOpen_structure k κ c₂ j₂)
  let e₁ (E : IntermediateField k κ) (hE : FiniteDimensional k E) :=
    let _ : FiniteDimensional k E := hE
    let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    constantCoverRationalPointOfOriginalEquiv (E := E) c₁ j₁
  let e₂ (E : IntermediateField k κ) (hE : FiniteDimensional k E) :=
    let _ : FiniteDimensional k E := hE
    let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    constantCoverRationalPointOfOriginalEquiv (E := E) c₂ j₂
  let n (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E) :=
    (hStages E hE hBE).choose
  let u (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E) :=
    (e₁ E hE).trans ((n E hE hBE).trans (e₂ E hE).symm)
  have hNative (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E)
      (P : Over.mk (Spec.algebraMap k E) ⟶ O₁) :
      e₂ E hE (u E hE hBE P) = n E hE hBE (e₁ E hE P) := (e₂ E hE).apply_symm_apply _
  have hPlace (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E)
      (P : Over.mk (Spec.algebraMap k E) ⟶ O₁) :
      v (p₁ (intermediateFieldPointMap E ≫ P)) =
        p₂ (intermediateFieldPointMap E ≫ u E hE hBE P) := by
    let _ : FiniteDimensional k E := hE
    have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    let p := e₁ E hE P
    let q := e₂ E hE (u E hE hBE P)
    let cE₁ := constantBaseChangeCompactificationStructure k E c₁
    let cE₂ := constantBaseChangeCompactificationStructure k E c₂
    let jE₁ := constantBaseChangeOpen k E c₁ j₁
    let jE₂ := constantBaseChangeOpen k E c₂ j₂
    let Z₁ := constantBaseChangeCompactification k E (j₁ ≫ c₁)
    let Z₂ := constantBaseChangeCompactification k E (j₂ ≫ c₂)
    let _ : Algebra E Z₁.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E Z₂.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let A₁ := Inertia.rationalPointEquivDegreeOneInteriorPlace cE₁ jE₁
    let A₂ := Inertia.rationalPointEquivDegreeOneInteriorPlace cE₂ jE₂
    let L₁ := fun P => constantCoverRationalGeometricPlaceLift k κ E c₁ j₁
      ⟨(A₁ P).val, (A₁ P).val.isRational_iff_deg_eq_one.mpr (A₁ P).property.2⟩
    let L₂ := fun P => constantCoverRationalGeometricPlaceLift k κ E c₂ j₂
      ⟨(A₂ P).val, (A₂ P).val.isRational_iff_deg_eq_one.mpr (A₂ P).property.2⟩
    have hl : L₁ p = p₁ (intermediateFieldPointMap E ≫ P) :=
      constantCoverRationalGeometricPlaceLift_point k κ E c₁ j₁ p _
        (constantCoverRationalPointOfOriginal_geomProjection E c₁ j₁ P)
    have hr : L₂ q = p₂ (intermediateFieldPointMap E ≫ u E hE hBE P) :=
      constantCoverRationalGeometricPlaceLift_point k κ E c₂ j₂ q _
        (constantCoverRationalPointOfOriginal_geomProjection E c₂ j₂ (u E hE hBE P))
    have hg : v (L₁ p) = L₂ (n E hE hBE p) := (hStages E hE hBE).choose_spec.2 p
    exact (congrArg v hl.symm).trans
      (hg.trans ((congrArg L₂ (hNative E hE hBE P).symm).trans hr))
  obtain ⟨w, hw, _⟩ := existsUnique_openPointEquiv_of_cofinalPlaces (j₁ ≫ c₁) (j₂ ≫ c₂) B
    p₁ p₂
    (originalGeometricRationalPointPlace_injective (j₁ ≫ c₁) Q₁
      (originalGeometricOpen_structure k κ c₁ j₁))
    (originalGeometricRationalPointPlace_injective (j₂ ≫ c₂) Q₂
      (originalGeometricOpen_structure k κ c₂ j₂))
    v u hPlace
  refine ⟨w, ?_⟩
  intro E hE hBE
  let _ : FiniteDimensional k E := hE
  have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  unfold originalMarkedPointCorrespondenceAtStage
  refine ⟨n E hE hBE, ?_, ?_⟩
  · intro P
    have hF := (hStages E hE hBE).choose_spec.1 P
    have hn : n E hE hBE P = (hStages E hE hBE).choose P := rfl
    rw [hn]
    exact hF
  · intro P
    let R := u E hE hBE P
    let jD := tameBoundaryComplementHom c₂ j₂ D₂ hD₂
    let a := intermediateFieldPointMap E
    have he : originalBoundaryPointOfConstantCover c₂ j₂ D₂ hD₂
        (n E hE hBE (constantCoverRationalPointOfOriginal c₁ j₁ P)) = R ≫ jD :=
      (congrArg (originalBoundaryPointOfConstantCover c₂ j₂ D₂ hD₂)
        (hNative E hE hBE P).symm).trans
        (originalBoundaryPointOfConstantCover_ofOriginal c₂ j₂ D₂ hD₂ R)
    exact (congrArg (· ≫ jD) (hw E hE hBE P)).trans
      ((Category.assoc a R jD).trans (congrArg (a ≫ ·) he.symm))

end EtaleFundamentalGroups.Tame
