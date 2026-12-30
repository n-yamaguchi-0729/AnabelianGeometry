/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverJacobianTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryJacobianTransfer
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation

public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalBoundaryJacobianAbel

/-! # Marked geometric Jacobian points from the finite constant covers -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve

namespace EtaleFundamentalGroups.Tame

attribute [local instance] originalJacobianNativeSmooth originalJacobianNativeGeometricallyIntegral
  GeometricallyIrreducible.geometricallyConnected Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

section Stage

variable (k E : Type u) [Field k] [Finite k] [Field E] [Finite E] [Algebra k E]
  [IsFiniteEtale (Spec.algebraMap k E)]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))

local notation "s" => Spec.algebraMap k E
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "KE" => Scheme.functionField ZE
local notation "DL" => D.changeBaseOfIdentity s
local notation "e" => pullbackSymmetry s c

/-- A Cartier presentation of the native boundary and its comparison with
the scalar extension of the given original modulus. -/
structure JacobianBoundaryStage where
  /-- Degree of the native finite Cartier divisor. -/
  degree : ℕ
  /-- The native Cartier presentation of the boundary. -/
  divisor : RelEffCartierDiv cE degree (𝟙 (Spec (.of E)))
  /-- Its field modulus is the tame boundary. -/
  boundary :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    (boundaryCurveModel cE jE).functionFieldModulus divisor =
      Inertia.openSourceBoundaryModulus cE jE
  /-- Identification with the full scalar-extended original modulus. -/
  modulusIso : divisor.I.subscheme ≅ (DL).I.subscheme
  /-- The inclusion morphisms agree under the compactification comparison. -/
  square : modulusCurveMap divisor ≫ (e).hom = modulusIso.hom ≫ modulusCurveMap DL

/-- A rational presentation for the actual function field of the native stage. -/
@[expose]
def jacobianBoundaryStageFieldAlgebra :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    { a : Algebra (RatFunc E) KE //
      let _ : Algebra (RatFunc E) KE := a
      IsScalarTower E (RatFunc E) KE ∧
        FiniteDimensional (RatFunc E) KE ∧ Algebra.IsSeparable (RatFunc E) KE } := by
  intro coeff
  let p := Scheme.fromSpecStalk ZE (genericPoint ZE)
  exact CurveModel.genericFieldSourceRatFuncAlgebra (jE ≫ cE) p
    (fromSpecStalk_genericPoint_comp_base (jE ≫ cE))

omit [Finite k] [IsIntegral X] [IsNormalIntegral X] [IsProper c] [GeometricallyIntegral c] in
/-- The principal-divisor property on the actual native function field. -/
theorem jacobianBoundaryStagePrincipalDivisors :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    HasPrincipalDivisors E KE := by
  intro coeff
  let p := Scheme.fromSpecStalk ZE (genericPoint ZE)
  exact CurveModel.genericFieldSource_hasPrincipalDivisors (jE ≫ cE) p
    (fromSpecStalk_genericPoint_comp_base (jE ≫ cE))

end Stage

/-- For each finite intermediate field, take a Cartier presentation of its
actual native boundary and its proved comparison with the original modulus. -/
def originalJacobianBoundaryStage
    (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ] [IsAlgClosure k κ]
    (E : IntermediateField k κ) [FiniteDimensional k E] [Finite E]
    [IsFiniteEtale (Spec.algebraMap k E)]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsIntegral U] [IsNormalIntegral U]
    (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
    {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
    (hD : let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j) :
    JacobianBoundaryStage k E c j D :=
  Classical.choice (by
    let cE := constantBaseChangeCompactificationStructure k E c
    let jE := constantBaseChangeOpen k E c j
    obtain ⟨dE, DE, hDE⟩ := exists_relativeDivisor_of_tameBoundary cE jE
    obtain ⟨b, w⟩ := constantCoverCartierBoundary_exists_modulusIso k κ E c j D DE hD hDE
    exact ⟨⟨dE, DE, hDE, b, w⟩⟩)

end EtaleFundamentalGroups.Tame

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] constantCoverTameGeometricKernel_compactSpace
  GeometricallyIrreducible.geometricallyConnected

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsLocallyNoetherian U₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  [GeometricallyIntegral c₁]
  (c₂ : X₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁] [GeometricallyConnected (j₁ ≫ c₁)]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]

variable (sigma : Set ℕ)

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

variable
  {d₁ d₂ : ℕ}
  (D₁ : RelEffCartierDiv c₁ d₁ (𝟙 (Spec (.of k))))
  (D₂ : RelEffCartierDiv c₂ d₂ (𝟙 (Spec (.of k))))
  (hD₁ : let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
      (boundaryCurveModel c₁ j₁).functionFieldModulus D₁ = Inertia.openSourceBoundaryModulus c₁ j₁)
  (hD₂ : let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
      (boundaryCurveModel c₂ j₂).functionFieldModulus D₂ = Inertia.openSourceBoundaryModulus c₂ j₂)

local notation "J1" => CommGrp.X (groupScheme c₁ D₁)
local notation "J2" => CommGrp.X (groupScheme c₂ D₂)

include hΦ hD₁ hD₂ in
/-- Over a finite coefficient field, transport the marked map to points of
the original generalized Jacobians. -/
def originalMarkedJacobianEquiv_atStage (E : IntermediateField k κ) [FiniteDimensional k E] :
    (Over.mk (Spec.algebraMap k E) ⟶ J1) ≃* (Over.mk (Spec.algebraMap k E) ⟶ J2) := by
  let : Finite E := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let ZE₁ := constantBaseChangeCompactification k E (j₁ ≫ c₁)
  let ZE₂ := constantBaseChangeCompactification k E (j₂ ≫ c₂)
  let : Algebra E ZE₁.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let : Algebra E ZE₂.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let p₁ := jacobianBoundaryStageFieldAlgebra k E c₁ j₁
  let p₂ := jacobianBoundaryStageFieldAlgebra k E c₂ j₂
  let : Algebra (RatFunc E) ZE₁.functionField := p₁.val
  let : Algebra (RatFunc E) ZE₂.functionField := p₂.val
  have : IsScalarTower E (RatFunc E) ZE₁.functionField := p₁.property.1
  have : IsScalarTower E (RatFunc E) ZE₂.functionField := p₂.property.1
  have : FunctionField E ZE₁.functionField := p₁.property.2.1
  have : FunctionField E ZE₂.functionField := p₂.property.2.1
  have : HasPrincipalDivisors E ZE₁.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₁ j₁
  have : HasPrincipalDivisors E ZE₂.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₂ j₂
  let d₁ := originalJacobianBoundaryStage k κ E c₁ j₁ D₁ hD₁
  let d₂ := originalJacobianBoundaryStage k κ E c₂ j₂ D₂ hD₂
  let A := constantCoverOriginalJacobianPointEquiv c₁ D₁ d₁.divisor d₁.modulusIso d₁.square
  let B := constantCoverOriginalJacobianPointEquiv c₂ D₂ d₂.divisor d₂.modulusIso d₂.square
  let ρ := constantCoverJacobianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    d₁.divisor d₂.divisor d₁.boundary d₂.boundary
  exact A.symm.trans (ρ.trans B)

private theorem conjugatedPointEquiv_tower
    {AE BE AF BF AE' BE' AF' BF' : Type*}
    (eAE : AE ≃ AE') (eBE : BE ≃ BE') (eAF : AF ≃ AF') (eBF : BF ≃ BF')
    (pE : AE → BE) (pF : AF → BF)
    (tA : AE → AF) (tB : BE → BF) (rA : AE' → AF') (rB : BE' → BF')
    (hA : ∀ x, eAF (tA x) = rA (eAE x))
    (hB : ∀ x, eBF (tB x) = rB (eBE x))
    (hp : ∀ x, pF (tA x) = tB (pE x)) (x : AE') :
    eBF (pF (eAF.symm (rA x))) = rB (eBE (pE (eAE.symm x))) := by
  let z := eAE.symm x
  have h := (hA z).trans (congrArg rA (eAE.apply_symm_apply x))
  exact (congrArg (fun q => eBF (pF q)) (eAF.symm_apply_eq.mpr h.symm)).trans
    ((congrArg eBF (hp z)).trans (hB (pE z)))

/-- The marked isomorphisms on the points of the original Jacobians commute
with inclusion of finite coefficient fields. -/
theorem originalMarkedJacobianEquiv_atStage_transfer
    (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
    (hEF : E ≤ F) (x : Over.mk (Spec.algebraMap k E) ⟶ J1) :
    originalMarkedJacobianEquiv_atStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ F
        (intermediateFieldPointInclusion hEF ≫ x) =
      intermediateFieldPointInclusion hEF ≫
        originalMarkedJacobianEquiv_atStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E x := by
  let : Finite E := Module.finite_of_finite k
  let : Finite F := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsAlgClosure F κ :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsSepClosure F κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
  have : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
  have : IsFiniteEtale (Spec.algebraMap k F) := constantField_specMap_isFiniteEtale k F
  let _ : SMul E (RatFunc E) := (inferInstance : Algebra E (RatFunc E)).toSMul
  let _ : SMul F (RatFunc F) := (inferInstance : Algebra F (RatFunc F)).toSMul
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let ZE₁ := constantBaseChangeCompactification k E (j₁ ≫ c₁)
  let ZE₂ := constantBaseChangeCompactification k E (j₂ ≫ c₂)
  let : Algebra E ZE₁.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let : Algebra E ZE₂.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let p₁ := jacobianBoundaryStageFieldAlgebra k E c₁ j₁
  let p₂ := jacobianBoundaryStageFieldAlgebra k E c₂ j₂
  let : Algebra (RatFunc E) ZE₁.functionField := p₁.val
  let : Algebra (RatFunc E) ZE₂.functionField := p₂.val
  have : IsScalarTower E (RatFunc E) ZE₁.functionField := p₁.property.1
  have : IsScalarTower E (RatFunc E) ZE₂.functionField := p₂.property.1
  have : FunctionField E ZE₁.functionField := p₁.property.2.1
  have : FunctionField E ZE₂.functionField := p₂.property.2.1
  have : HasPrincipalDivisors E ZE₁.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₁ j₁
  have : HasPrincipalDivisors E ZE₂.functionField :=
    jacobianBoundaryStagePrincipalDivisors k E c₂ j₂
  let cF₁ := constantBaseChangeCompactificationStructure k F c₁
  let cF₂ := constantBaseChangeCompactificationStructure k F c₂
  let jF₁ := constantBaseChangeOpen k F c₁ j₁
  let jF₂ := constantBaseChangeOpen k F c₂ j₂
  let ZF₁ := constantBaseChangeCompactification k F (j₁ ≫ c₁)
  let ZF₂ := constantBaseChangeCompactification k F (j₂ ≫ c₂)
  let : Algebra F ZF₁.functionField := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
  let : Algebra F ZF₂.functionField := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
  let q₁ := jacobianBoundaryStageFieldAlgebra k F c₁ j₁
  let q₂ := jacobianBoundaryStageFieldAlgebra k F c₂ j₂
  let : Algebra (RatFunc F) ZF₁.functionField := q₁.val
  let : Algebra (RatFunc F) ZF₂.functionField := q₂.val
  have : IsScalarTower F (RatFunc F) ZF₁.functionField := q₁.property.1
  have : IsScalarTower F (RatFunc F) ZF₂.functionField := q₂.property.1
  have : FunctionField F ZF₁.functionField := q₁.property.2.1
  have : FunctionField F ZF₂.functionField := q₂.property.2.1
  have : HasPrincipalDivisors F ZF₁.functionField :=
    jacobianBoundaryStagePrincipalDivisors k F c₁ j₁
  have : HasPrincipalDivisors F ZF₂.functionField :=
    jacobianBoundaryStagePrincipalDivisors k F c₂ j₂
  let dE₁ := originalJacobianBoundaryStage k κ E c₁ j₁ D₁ hD₁
  let dE₂ := originalJacobianBoundaryStage k κ E c₂ j₂ D₂ hD₂
  let dF₁ := originalJacobianBoundaryStage k κ F c₁ j₁ D₁ hD₁
  let dF₂ := originalJacobianBoundaryStage k κ F c₂ j₂ D₂ hD₂
  let eE₁ := constantCoverOriginalJacobianPointEquiv
    c₁ D₁ dE₁.divisor dE₁.modulusIso dE₁.square
  let eE₂ := constantCoverOriginalJacobianPointEquiv
    c₂ D₂ dE₂.divisor dE₂.modulusIso dE₂.square
  let eF₁ := constantCoverOriginalJacobianPointEquiv
    c₁ D₁ dF₁.divisor dF₁.modulusIso dF₁.square
  let eF₂ := constantCoverOriginalJacobianPointEquiv
    c₂ D₂ dF₂.divisor dF₂.modulusIso dF₂.square
  let pE := constantCoverJacobianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    dE₁.divisor dE₂.divisor dE₁.boundary dE₂.boundary
  let pF := constantCoverJacobianEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    dF₁.divisor dF₂.divisor dF₁.boundary dF₂.boundary
  let t₁ := constantCoverJacobianPointTransfer k κ E F hEF c₁ j₁ Ω₁
    dE₁.divisor dF₁.divisor dE₁.boundary dF₁.boundary
  let t₂ := constantCoverJacobianPointTransfer k κ E F hEF c₂ j₂ Ω₂
    dE₂.divisor dF₂.divisor dE₂.boundary dF₂.boundary
  have h₁ := constantCoverJacobianPointTransfer_original
    k κ E F hEF c₁ D₁ dE₁.divisor dF₁.divisor j₁ Ω₁
    dE₁.boundary dF₁.boundary dE₁.modulusIso dF₁.modulusIso dE₁.square dF₁.square
  have h₂ := constantCoverJacobianPointTransfer_original
    k κ E F hEF c₂ D₂ dE₂.divisor dF₂.divisor j₂ Ω₂
    dE₂.boundary dF₂.boundary dE₂.modulusIso dF₂.modulusIso dE₂.square dF₂.square
  have h := constantCoverJacobianEquivOfMarked_transfer
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ F hEF
    dE₁.divisor dE₂.divisor dF₁.divisor dF₂.divisor
    dE₁.boundary dE₂.boundary dF₁.boundary dF₂.boundary
  exact conjugatedPointEquiv_tower eE₁.toEquiv eE₂.toEquiv eF₁.toEquiv eF₂.toEquiv
    pE pF t₁ t₂ (intermediateFieldPointInclusion hEF ≫ ·)
    (intermediateFieldPointInclusion hEF ≫ ·) h₁ h₂ h x

/-- The original marking determines a unique group isomorphism on the
points over the algebraic closure, with the prescribed finite-stage maps. -/
theorem existsUnique_originalMarkedGeometricJacobianEquiv :
    ∃! ψ : (Over.mk (Spec.algebraMap k κ) ⟶ J1) ≃*
        (Over.mk (Spec.algebraMap k κ) ⟶ J2),
      ∀ (E : IntermediateField k κ) (hE : FiniteDimensional k E)
        (P : Over.mk (Spec.algebraMap k E) ⟶ J1),
      ψ (intermediateFieldPointMap E ≫ P) = intermediateFieldPointMap E ≫
        (let _ : FiniteDimensional k E := hE
         originalMarkedJacobianEquiv_atStage
           k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E P) := by
  let ψ (E : IntermediateField k κ) (hE : FiniteDimensional k E) :=
    let _ : FiniteDimensional k E := hE
    originalMarkedJacobianEquiv_atStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E
  apply existsUnique_jacobianPointEquiv_of_compatibleStages c₁ c₂ D₁ D₂ ψ
  intro E F hE hF hEF P
  let _ : FiniteDimensional k E := hE
  let _ : FiniteDimensional k F := hF
  exact originalMarkedJacobianEquiv_atStage_transfer
    k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E F hEF P


section Abel

attribute [local instance] originalJacobianNativeSmooth
  originalJacobianNativeGeometricallyIntegral

variable (E : IntermediateField k κ) [FiniteDimensional k E]

local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁
local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂
local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁
local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂
local notation "ZE₁" => constantBaseChangeCompactification k E (j₁ ≫ c₁)
local notation "ZE₂" => constantBaseChangeCompactification k E (j₂ ≫ c₂)
local notation "KE₁" => Scheme.functionField ZE₁
local notation "KE₂" => Scheme.functionField ZE₂

/-- The original finite-stage map preserves the two Abel arguments
under the rational-point correspondence defined by marked Frobenius. -/
theorem originalMarkedJacobianEquiv_atStage_abel :
    let _ : Finite E := Module.finite_of_finite k
    let _ : IsAlgClosure E κ :=
      ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) E⟩
    let _ : IsSepClosure E κ :=
      ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
    let _ : IsFiniteEtale (Spec.algebraMap k E) := constantField_specMap_isFiniteEtale k E
    let P₁ := {P : Spec (.of E) ⟶ ZE₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _}
    let P₂ := {P : Spec (.of E) ⟶ ZE₂ // P ≫ (jE₂ ≫ cE₂) = 𝟙 _}
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let p₁ := jacobianBoundaryStageFieldAlgebra k E c₁ j₁
    let p₂ := jacobianBoundaryStageFieldAlgebra k E c₂ j₂
    let _ : Algebra (RatFunc E) KE₁ := p₁.val
    let _ : Algebra (RatFunc E) KE₂ := p₂.val
    let _ : IsScalarTower E (RatFunc E) KE₁ := p₁.property.1
    let _ : IsScalarTower E (RatFunc E) KE₂ := p₂.property.1
    let _ : FunctionField E KE₁ := p₁.property.2.1
    let _ : FunctionField E KE₂ := p₂.property.2.1
    let _ : HasPrincipalDivisors E KE₁ := jacobianBoundaryStagePrincipalDivisors k E c₁ j₁
    let _ : HasPrincipalDivisors E KE₂ := jacobianBoundaryStagePrincipalDivisors k E c₂ j₂
    ∀ (u : P₁ ≃ P₂)
      (_ : ∀ P, rationalPointRayFrobenius cE₂ jE₂ (u P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P)) (P Q : P₁),
    let y₁ := originalBoundaryPointOfConstantCover c₁ j₁ D₁ hD₁
    let y₂ := originalBoundaryPointOfConstantCover c₂ j₂ D₂ hD₂
    originalMarkedJacobianEquiv_atStage k κ c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ D₁ D₂ hD₁ hD₂ E
      (modulusAbelDifferencePoint c₁ D₁ (y₁ P) (y₁ Q)) =
      modulusAbelDifferencePoint c₂ D₂ (y₂ (u P)) (y₂ (u Q)) := by
  intro finiteE closureE sepE etaleE P₁ P₂ coeff₁ coeff₂ p₁ p₂ alg₁ alg₂ t₁ t₂ fun₁ fun₂
    principal₁ principal₂ u hu P Q y₁ y₂
  let d₁ := originalJacobianBoundaryStage k κ E c₁ j₁ D₁ hD₁
  let d₂ := originalJacobianBoundaryStage k κ E c₂ j₂ D₂ hD₂
  let A := constantCoverOriginalJacobianPointEquiv c₁ D₁ d₁.divisor d₁.modulusIso d₁.square
  let B := constantCoverOriginalJacobianPointEquiv c₂ D₂ d₂.divisor d₂.modulusIso d₂.square
  let ρ := constantCoverJacobianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    d₁.divisor d₂.divisor d₁.boundary d₂.boundary
  let a := tameBoundaryComplementPoint cE₁ jE₁ d₁.divisor P d₁.boundary ≫
    modulusAbelMap cE₁ d₁.divisor (tameBoundaryComplementPoint cE₁ jE₁ d₁.divisor Q d₁.boundary)
  let b := tameBoundaryComplementPoint cE₂ jE₂ d₂.divisor (u P) d₂.boundary ≫
    modulusAbelMap cE₂ d₂.divisor (tameBoundaryComplementPoint cE₂ jE₂ d₂.divisor (u Q) d₂.boundary)
  have hA : A a = modulusAbelDifferencePoint c₁ D₁ (y₁ P) (y₁ Q) :=
    constantCoverOriginalJacobianPointEquiv_abelDifference c₁ j₁ D₁ d₁.divisor hD₁
      d₁.modulusIso d₁.square d₁.boundary P Q
  have hB : B b = modulusAbelDifferencePoint c₂ D₂ (y₂ (u P)) (y₂ (u Q)) :=
    constantCoverOriginalJacobianPointEquiv_abelDifference c₂ j₂ D₂ d₂.divisor hD₂
      d₂.modulusIso d₂.square d₂.boundary (u P) (u Q)
  have hρ : ρ a = b := constantCoverJacobianEquivOfMarked_abel
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ d₁.divisor d₂.divisor d₁.boundary d₂.boundary u hu Q P
  have h : A.symm (modulusAbelDifferencePoint c₁ D₁ (y₁ P) (y₁ Q)) = a :=
    (congrArg A.symm hA.symm).trans (A.symm_apply_apply a)
  exact (congrArg (fun x => B (ρ x)) h).trans ((congrArg B hρ).trans hB)

end Abel
end EtaleFundamentalGroups.Tame
