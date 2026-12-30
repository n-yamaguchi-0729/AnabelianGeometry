/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.RationalGeometricPlaceLifts
public import Nyll.AnabelianGeometry.FiniteField.RayClass.JacobianFinitePointDescent
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalMarkedGeometricAbel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.NativeGeometricPointCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.Tame.RationalPointFrobenius
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient

/-! # The finite-stage comparison induced by a geometric point correspondence -/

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

local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "S[" E "]" => Over.mk (Spec.algebraMap k E)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)

local notation "Q₁" => coefficientModelMap (Spec.algebraMap k κ) c₁ j₁ ≫
  Limits.pullback.fst (Spec.algebraMap k κ) c₁
local notation "Q₂" => coefficientModelMap (Spec.algebraMap k κ) c₂ j₂ ≫
  Limits.pullback.fst (Spec.algebraMap k κ) c₂
local notation "P₁" => originalGeometricRationalPointPlace (j₁ ≫ c₁) Q₁
  (originalGeometricOpen_structure k κ c₁ j₁)
local notation "P₂" => originalGeometricRationalPointPlace (j₂ ≫ c₂) Q₂
  (originalGeometricOpen_structure k κ c₂ j₂)

omit [IsAlgClosed κ] in
/-- If the place map realizes a marked geometric point bijection, then the latter's
finite-stage descent also identifies the two lifts to geometric places. -/
theorem nativeGeometricPointStageComparison_of_marked
    (w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂))
    (hpoint : ∀ P, v (P₁ P) = P₂ (w P))
    (E : IntermediateField k κ) [FiniteDimensional k E]
    (e : (S[E] ⟶ O₁) ≃ (S[E] ⟶ O₂))
    (hstage : OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E e)
    (he : ∀ P, w (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e P) :
    NativeGeometricPointStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E := by
  unfold NativeGeometricPointStageComparison
  intro finiteE closureE sepE etaleE cE₁ cE₂ jE₁ jE₂ Z₁ Z₂ coeff₁ coeff₂
    p₁ p₂ hp₁ hp₂ R₁ R₂ alg₁ alg₂ tower₁ tower₂ fun₁ fun₂ prin₁ prin₂ A B U V L₁ L₂
  let e₁ := constantCoverRationalPointOfOriginalEquiv (E := E) c₁ j₁
  let e₂ := constantCoverRationalPointOfOriginalEquiv (E := E) c₂ j₂
  let u := e₁.symm.trans (e.trans e₂)
  have hu (P : S[E] ⟶ O₁) : u (e₁ P) = e₂ (e P) :=
    congrArg (fun a => e₂ (e a)) (e₁.symm_apply_apply P)
  refine ⟨u, ?_, ?_⟩
  · intro p
    obtain ⟨P, rfl⟩ := e₁.surjective p
    rw [hu]
    exact hstage.1 P
  · intro p
    obtain ⟨P, rfl⟩ := e₁.surjective p
    rw [hu]
    have hleft : L₁ (e₁ P) = P₁ (intermediateFieldPointMap E ≫ P) :=
      constantCoverRationalGeometricPlaceLift_point k κ E c₁ j₁ (e₁ P) _
        (congrArg (Spec.algebraMap E κ ≫ ·) (constantCoverRationalPointOfOriginal_comp c₁ j₁ P))
    have hright : L₂ (e₂ (e P)) = P₂ (intermediateFieldPointMap E ≫ e P) :=
      constantCoverRationalGeometricPlaceLift_point k κ E c₂ j₂ (e₂ (e P)) _
        (congrArg (Spec.algebraMap E κ ≫ ·)
          (constantCoverRationalPointOfOriginal_comp c₂ j₂ (e P)))
    exact (congrArg v hleft).trans
      ((hpoint _).trans ((congrArg P₂ (he P)).trans hright.symm))

end EtaleFundamentalGroups.Tame
