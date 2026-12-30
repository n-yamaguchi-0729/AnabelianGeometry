/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalOpenPointCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedHyperbolicOpenPointStage
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointStageCoefficient
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedProperOpenPointTower
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenPointTowerCoefficient

/-! # The geometric Abel–Jacobi diagram for marked hyperbolic curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve AlgebraicGeometry.GeneralizedJacobian
open FunctionField.RayClass LocalClassFieldTheory
open AnabelianGeometry.WeightFiltration AnabelianGeometry.FiniteField
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open scoped CategoryTheory.MonObj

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

local notation "B₁" => GeometricBoundaryPoint k κ c₁ j₁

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

variable {degree₂ : ℕ} (D₂ : RelEffCartierDiv c₂ degree₂ (𝟙 (Spec (.of k))))
  (hD₂ : let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)

variable {degree₁ : ℕ} (D₁ : RelEffCartierDiv c₁ degree₁ (𝟙 (Spec (.of k))))
  (hD₁ : let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    (boundaryCurveModel c₁ j₁).functionFieldModulus D₁ = Inertia.openSourceBoundaryModulus c₁ j₁)

local notation "J₁" => CommGrp.X (groupScheme c₁ D₁)
local notation "J₂" => CommGrp.X (groupScheme c₂ D₂)

/-- The geometric correspondence retains every marked Frobenius label, descends
to the specified finite stages and intertwines the full action on coefficients.
The Jacobian comparison with these stage restrictions is unique. -/
theorem exists_originalMarkedGeometricJacobianEquiv_abel_stages_of_hyperbolic
    (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hHyp : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + Nat.card B₁) :
    ∃ w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂),
      (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E),
        let _ : FiniteDimensional k E := hE
        ∃ e : (Over.mk (Spec.algebraMap k E) ⟶ O₁) ≃ (Over.mk (Spec.algebraMap k E) ⟶ O₂),
          OriginalMarkedOpenPointFrobeniusAtStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ E e ∧
          ∀ P, w (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫ e P) ∧
      (∀ (τ : Gal(κ/k)) (P : Sκ ⟶ O₁),
        w (originalPointCoefficientMap τ ≫ P) = originalPointCoefficientMap τ ≫ w P) ∧
      ∃! ψ : (Sκ ⟶ J₁) ≃* (Sκ ⟶ J₂),
        (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E)
          (P : Over.mk (Spec.algebraMap k E) ⟶ J₁),
          ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫
            (let _ : FiniteDimensional k E := hE
             originalMarkedJacobianEquiv_atStage
               k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E P)) ∧
        ∀ P Q : Sκ ⟶ O₁,
          ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)
              (Q ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)) =
            modulusAbelDifferencePoint c₂ D₂ (w P ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂)
              (w Q ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂) := by
  obtain ⟨ℓ, hℓ, hprime, hunit⟩ := hprime
  have : Fact ℓ.Prime := ⟨hprime⟩
  have hne : ℓ ≠ ringChar k := fun h =>
    hunit.ne_zero (by rw [h, ringChar.Nat.cast_ringChar])
  let B : IntermediateField k κ := ⊥
  have : FiniteDimensional k B := inferInstanceAs (FiniteDimensional k (⊥ : IntermediateField k κ))
  let stage (E : IntermediateField k κ) (hE : FiniteDimensional k E) :=
    let _ : FiniteDimensional k E := hE
    exists_originalMarkedHyperbolicOpenPointStage k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
      hHyp ℓ (ringChar k) hℓ hne E
  obtain ⟨w, hw, _⟩ := existsUnique_originalMarkedOpenPointEquiv_of_frobeniusStages
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ B
    (fun E hE _ => (stage E hE).choose) (fun E hE _ => (stage E hE).choose_spec)
  refine ⟨w, ?_, ?_, existsUnique_originalMarkedGeometricJacobianEquiv_abel
    k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ w ?_⟩
  · intro E hE
    let _ : FiniteDimensional k E := hE
    exact ⟨(stage E hE).choose, (stage E hE).choose_spec, hw E hE bot_le⟩
  · refine originalOpenPointEquiv_coefficient (j₁ ≫ c₁) (j₂ ≫ c₂) B
      (fun E hE _ => (stage E hE).choose) w hw ?_
    intro E hE _
    let _ : FiniteDimensional k E := hE
    exact originalMarkedOpenPointFrobeniusAtStage_coefficient k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
      E (stage E hE).choose (stage E hE).choose_spec
  · intro E hE
    let _ : FiniteDimensional k E := hE
    exact originalMarkedPointCorrespondenceAtStage_of_frobenius k κ c₁ c₂ j₁ j₂ sigma Φ hΦ
      D₂ hD₂ E w (stage E hE).choose (stage E hE).choose_spec (hw E hE bot_le)

/-- The marked Frobenius labels at all finite fields determine a single geometric
point correspondence. Taking differences removes the base point simultaneously
over every field of definition, including for proper hyperbolic curves. -/
theorem exists_originalMarkedGeometricJacobianEquiv_abel_of_hyperbolic
    (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hHyp : 2 < 2 * SmoothProperCurve.geometricGenus k c₁ + Nat.card B₁) :
    ∃ w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂),
      ∃! ψ : (Sκ ⟶ J₁) ≃* (Sκ ⟶ J₂),
        (∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E)
          (P : Over.mk (Spec.algebraMap k E) ⟶ J₁),
          ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫
            (let _ : FiniteDimensional k E := hE
             originalMarkedJacobianEquiv_atStage
               k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E P)) ∧
        ∀ P Q : Sκ ⟶ O₁,
          ψ (modulusAbelDifferencePoint c₁ D₁ (P ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)
              (Q ≫ tameBoundaryComplementHom c₁ j₁ D₁ hD₁)) =
            modulusAbelDifferencePoint c₂ D₂ (w P ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂)
              (w Q ≫ tameBoundaryComplementHom c₂ j₂ D₂ hD₂) := by
  obtain ⟨w, _, _, hψ⟩ := exists_originalMarkedGeometricJacobianEquiv_abel_stages_of_hyperbolic
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ D₂ hD₂ D₁ hD₁ hprime hHyp
  exact ⟨w, hψ⟩

end EtaleFundamentalGroups.Tame
