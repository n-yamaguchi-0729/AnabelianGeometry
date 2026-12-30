/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRayDegree
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameBoundaryJacobianAbel

/-! # Generalized Jacobian points and the original marked constant-cover isomorphisms -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian AlgebraicCurve

open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

section MarkedNativeConstantCovers

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

attribute [local instance] constantCoverTameGeometricKernel_compactSpace

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  [GeometricallyConnected c₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  [GeometricallyConnected c₂]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (sigma : Set ℕ)

local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁

local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂

local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁

local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂

variable
  (Φ : ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)).toMonoidHom.ker
    ≃ₜ* ArithmeticQuotient sigma
      (tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)).toMonoidHom.ker)

variable
  (hΦ :
    let t₁ := tameArithmeticProjection k κ c₁ j₁ (Scheme.genericExtensionMorphism U₁ Ω₁)
    let t₂ := tameArithmeticProjection k κ c₂ j₂ (Scheme.genericExtensionMorphism U₂ Ω₂)
    let Q₁ := ArithmeticQuotient sigma t₁.toMonoidHom.ker
    let Q₂ := ArithmeticQuotient sigma t₂.toMonoidHom.ker
    let p₁ : Q₁ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₁
    let p₂ : Q₂ →ₜ* Gal(κ/k) := MixedAbelianProSigma.arithmeticProjection sigma t₂
    let e : Q₁ ≃* Q₂ := ContinuousMulEquiv.toMulEquiv Φ
    ∀ z : Q₁, p₂.toMonoidHom.toFun (e.toFun z) = p₁.toMonoidHom.toFun z)

section NativeMarkedRay

open FunctionField.RayClass

attribute [local instance] Inertia.smoothOpenCurve
  nativeConstantCoverCompactification_smoothOfRelativeDimension

local notation "ZE₁" => constantBaseChangeCompactification k E (j₁ ≫ c₁)

local notation "ZE₂" => constantBaseChangeCompactification k E (j₂ ≫ c₂)

local notation "KE₁" => Scheme.functionField ZE₁

local notation "KE₂" => Scheme.functionField ZE₂

local notation "mE₁" => Inertia.openSourceBoundaryModulus cE₁ jE₁

local notation "mE₂" => Inertia.openSourceBoundaryModulus cE₂ jE₂

local instance markedCoverGeometricallyIntegral {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] :
    GeometricallyIntegral (constantBaseChangeCompactificationStructure k E f) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : GeometricallyIntegral f := Smooth.geometricallyIntegral_of_geometricallyConnected f
  exact inferInstanceAs
    (GeometricallyIntegral (pullback.fst (originalConstantFieldCover k E).hom f))

variable {d₁ d₂ : ℕ}
  (D₁ : RelEffCartierDiv (constantBaseChangeCompactificationStructure k E c₁)
    d₁ (𝟙 (Spec (.of E))))
  (D₂ : RelEffCartierDiv (constantBaseChangeCompactificationStructure k E c₂)
    d₂ (𝟙 (Spec (.of E))))

local notation "J₁" =>
  (Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ CommGrp.X (groupScheme cE₁ D₁))
local notation "J₂" =>
  (Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ CommGrp.X (groupScheme cE₂ D₂))

include hΦ in
/-- The original marked map on the rational points of the two boundary
Jacobians, obtained by restricting to the degree-zero Artin groups. -/
def constantCoverJacobianEquivOfMarked :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      (_ : (boundaryCurveModel cE₁ jE₁).functionFieldModulus D₁ = mE₁)
      (_ : (boundaryCurveModel cE₂ jE₂).functionFieldModulus D₂ = mE₂), J₁ ≃* J₂ := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ hD₁ hD₂
  let e₁ := tameBoundaryJacobianRayEquiv cE₁ jE₁ D₁ hD₁
  let e₂ := tameBoundaryJacobianRayEquiv cE₂ jE₂ D₂ hD₂
  let e := constantCoverRayDegreeZeroEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  exact e₁.trans (e.trans e₂.symm)

/-- On Artin values the finite-stage Jacobian isomorphism is the original
marked isomorphism. -/
theorem constantCoverJacobianEquivOfMarked_artin :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      (hD₁ : (boundaryCurveModel cE₁ jE₁).functionFieldModulus D₁ = mE₁)
      (hD₂ : (boundaryCurveModel cE₂ jE₂).functionFieldModulus D₂ = mE₂) (P : J₁),
    (tameBoundaryJacobianRayEquiv cE₂ jE₂ D₂ hD₂
      (constantCoverJacobianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ P)).val =
      constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (tameBoundaryJacobianRayEquiv cE₁ jE₁ D₁ hD₁ P).val := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ hD₁ hD₂ P
  let e₁ := tameBoundaryJacobianRayEquiv cE₁ jE₁ D₁ hD₁
  let e₂ := tameBoundaryJacobianRayEquiv cE₂ jE₂ D₂ hD₂
  let e := constantCoverRayDegreeZeroEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  exact (congrArg Subtype.val (e₂.apply_symm_apply (e (e₁ P)))).trans
    (constantCoverRayDegreeZeroEquivOfMarked_val k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ (e₁ P))

local notation "P₁" =>
  {P : Spec (CommRingCat.of E) ⟶ ZE₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _}
local notation "P₂" =>
  {P : Spec (CommRingCat.of E) ⟶ ZE₂ // P ≫ (jE₂ ≫ cE₂) = 𝟙 _}

/-- The Abel–Jacobi diagram at a finite constant stage commutes for the
point correspondence determined by the original marked Frobenius map. -/
theorem constantCoverJacobianEquivOfMarked_abel :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      (hD₁ : (boundaryCurveModel cE₁ jE₁).functionFieldModulus D₁ = mE₁)
      (hD₂ : (boundaryCurveModel cE₂ jE₂).functionFieldModulus D₂ = mE₂)
      (u : P₁ ≃ P₂)
      (_ : ∀ P, rationalPointRayFrobenius cE₂ jE₂ (u P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P)) (b p : P₁),
    constantCoverJacobianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂
      (tameBoundaryComplementPoint cE₁ jE₁ D₁ p hD₁ ≫
        modulusAbelMap cE₁ D₁ (tameBoundaryComplementPoint cE₁ jE₁ D₁ b hD₁)) =
      tameBoundaryComplementPoint cE₂ jE₂ D₂ (u p) hD₂ ≫
        modulusAbelMap cE₂ D₂ (tameBoundaryComplementPoint cE₂ jE₂ D₂ (u b) hD₂) := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ hD₁ hD₂ u hu b p
  let e₁ := tameBoundaryJacobianRayEquiv cE₁ jE₁ D₁ hD₁
  let e₂ := tameBoundaryJacobianRayEquiv cE₂ jE₂ D₂ hD₂
  let e := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let a₁ : J₁ := tameBoundaryComplementPoint cE₁ jE₁ D₁ p hD₁ ≫
    modulusAbelMap cE₁ D₁ (tameBoundaryComplementPoint cE₁ jE₁ D₁ b hD₁)
  let a₂ : J₂ := tameBoundaryComplementPoint cE₂ jE₂ D₂ (u p) hD₂ ≫
    modulusAbelMap cE₂ D₂ (tameBoundaryComplementPoint cE₂ jE₂ D₂ (u b) hD₂)
  apply e₂.injective
  apply Subtype.ext
  have h₁ : (e₁ a₁).val =
      rationalPointRayFrobenius cE₁ jE₁ p / rationalPointRayFrobenius cE₁ jE₁ b :=
    tameBoundaryJacobianRayEquiv_abel cE₁ jE₁ D₁ hD₁ b p
  have h₂ : (e₂ a₂).val =
      rationalPointRayFrobenius cE₂ jE₂ (u p) / rationalPointRayFrobenius cE₂ jE₂ (u b) :=
    tameBoundaryJacobianRayEquiv_abel cE₂ jE₂ D₂ hD₂ (u b) (u p)
  have ha := constantCoverJacobianEquivOfMarked_artin
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ a₁
  refine ha.trans ((congrArg e h₁).trans ?_)
  exact (map_div e (rationalPointRayFrobenius cE₁ jE₁ p)
    (rationalPointRayFrobenius cE₁ jE₁ b)).trans
      ((congrArg₂ (· / ·) (hu p).symm (hu b).symm).trans h₂.symm)

end NativeMarkedRay
end MarkedNativeConstantCovers

end EtaleFundamentalGroups.Tame
