/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AssembledGeometricPointCorrespondence

/-! # The geometric Abel–Jacobi diagram from marked semilocal reconstruction -/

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
  Inertia.smoothOpenCurve FiniteEtale.genericPoint_isDominant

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

/-- The geometric Abel diagram for the actual point correspondence obtained by
marked semilocal reconstruction when there are at least three geometric cusps. -/
theorem exists_originalMarkedGeometricJacobianEquiv_abel_of_threeCusps
    (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k)) (hr : 3 ≤ Nat.card B₁) :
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
  obtain ⟨_, v, ε, _, _, _, _, _, B, hB, hStages⟩ :=
    exists_original_geometric_semilocalEquiv_of_marked k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  let _ : FiniteDimensional k B := hB
  have hPoints (E : IntermediateField k κ) (hE : FiniteDimensional k E) (hBE : B ≤ E) :
      let _ : FiniteDimensional k E := hE
      NativeGeometricPointStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v E := by
    let _ : FiniteDimensional k E := hE
    exact exists_nativeRationalPointEquiv_of_geometricSemilocalStage
      k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε B hStages E hBE
  obtain ⟨w, hw⟩ := exists_originalMarkedPointCorrespondence_of_cofinalPlaces
    k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v B D₂ hD₂ hPoints
  exact ⟨w, existsUnique_originalMarkedGeometricJacobianEquiv_abel_of_cofinal
    k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ B w hw⟩

end EtaleFundamentalGroups.Tame
