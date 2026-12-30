/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRay
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.MarkedRayClass
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy

/-! # Normalized degree in native constant-cover Artin coordinates -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups ProCGroups.Abelian AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory

open AnabelianGeometry.ArithmeticIsomorphisms

private theorem tameAbelianArithmetic_basepointChange
    (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω') ⟶ U)
    (t : fiber x ≅ fiber y) (z : TopologicalAbelianization (π₁ᵗ(c, j, x))) :
    TopologicalAbelianization.map (tameArithmeticProjection k κ c j y)
        (TopologicalAbelianization.congr (tameBasepointChange c j t) z) =
      TopologicalAbelianization.map (tameArithmeticProjection k κ c j x) z := by
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk _ z
  rw [TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.map_apply_mk,
    TopologicalAbelianization.map_apply_mk]
  apply congrArg (TopologicalAbelianization.mk Gal(κ/k))
  obtain ⟨γ, rfl⟩ := tameProjection_surjective c j x g
  rw [tameBasepointChange_projection, tameArithmeticProjection_apply_projection,
    tameArithmeticProjection_apply_projection]
  exact arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ (j ≫ c) x y t γ

section NativeTameConstantCover

attribute [local instance] Inertia.placeBaseAmbientAlgebra Inertia.placeBaseAmbientTower
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [GeometricallyConnected (j ≫ c)]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] [IsSepClosed Ω]

local notation "fC" => j ≫ c

local notation "WC" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale U) (pullback fC)
  (originalConstantFieldCover k E)

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "xC" => U.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ fC xC

variable [IsSepClosure U.functionField Ω]

variable [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ]
  [FiniteDimensional k E] [IsIntegral X] [IsNormalIntegral X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
  [IsOpenImmersion j]

variable [IsAlgClosure E κ] [IsSepClosure E κ]

section NativeRayComparison

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

attribute [local instance] nativeRayCoefficientPullback_isIntegral

open LocalClassFieldTheory ProCGroups.Abelian AnabelianGeometry.FiniteField

local notation "KE" => AlgebraicGeometry.Scheme.functionField
  (CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma WC))

local notation "mE" => Inertia.openSourceBoundaryModulus cE jE

local notation "RE" =>
  localAbsoluteAbelianProfinite KE ⧸ FunctionField.RayClass.artinRaySubgroup mE

omit [IsSepClosure k κ] in
/-- The native Artin coordinates compute the normalized degree at the
arithmetic fiber point of the original constant cover. -/
theorem constantCoverRayTameAbelianEquiv_degree :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Fintype E := Fintype.ofFinite E
    let _ : IsAlgClosed κ := IsAlgClosure.isAlgClosed E
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE] (a : RE),
    TopologicalAbelianization.lift (residueAbsoluteDegreeIn E κ)
        (TopologicalAbelianization.map (tameArithmeticProjection E κ cE jE xE)
          (constantCoverRayTameAbelianEquiv k κ E c j Ω a)) =
      FunctionField.RayClass.rayAbelianDegree mE a := by
  intro finiteConstants fintypeConstants
    algClosed coefficientAlgebra rationalAlgebra rationalTower functionField principalDivisors a
  let y := (WC).left.genericExtensionMorphism (SeparableClosure KE)
  let t := constantCoverSourceFiberIso k κ E c j Ω
  let π₁ := tameArithmeticProjection E κ cE jE y
  let π₂ := tameArithmeticProjection E κ cE jE xE
  let A := TopologicalAbelianization.congr (tameBasepointChange cE jE t)
  have : GeometricallyConnected (jE ≫ cE) := by
    rw [constantBaseChangeOpen_structure]
    exact MorphismProperty.pullback_fst
      (P := (show MorphismProperty Scheme from @GeometricallyConnected))
      (originalConstantFieldCover k E).hom (j ≫ c) inferInstance
  have : GeometricallyIntegral (jE ≫ cE) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (jE ≫ cE)
  change TopologicalAbelianization.lift (residueAbsoluteDegreeIn E κ)
    (TopologicalAbelianization.map π₂ (A (rayClassTameAbelianEquiv cE jE a))) = _
  have h := tameAbelianArithmetic_basepointChange E κ cE jE y xE t
    (rayClassTameAbelianEquiv cE jE a)
  refine (congrArg (TopologicalAbelianization.lift (residueAbsoluteDegreeIn E κ)) h).trans ?_
  rw [rayClassTameAbelianEquiv_apply]
  exact rayClassToTameAbelian_marked_degree κ cE jE a

end NativeRayComparison
end NativeTameConstantCover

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
  [IsLocallyNoetherian U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral X₂] [IsNormalIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [IsLocallyNoetherian U₂] [QuasiSeparatedSpace U₂]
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

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ (U₁.genericExtensionMorphism Ω₁)

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ (U₂.genericExtensionMorphism Ω₂)

local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁

local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂

local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁

local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂

local notation "xE₁" => arithmeticConstantFieldLift k E κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)

local notation "xE₂" => arithmeticConstantFieldLift k E κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)

local notation "πE₁" => tameArithmeticProjection E κ cE₁ jE₁ xE₁

local notation "πE₂" => tameArithmeticProjection E κ cE₂ jE₂ xE₂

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

local notation "ΦE" => constantCoverMarkedTameEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ

local notation "hΦE" =>
  constantCoverMarkedTameEquiv_over_base k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ

section NativeMarkedRay

open AlgebraicCurve LocalClassFieldTheory AnabelianGeometry.FiniteField

attribute [local instance] Inertia.smoothOpenCurve
  nativeConstantCoverCompactification_smoothOfRelativeDimension

local notation "ZE₁" => constantBaseChangeCompactification k E (j₁ ≫ c₁)

local notation "ZE₂" => constantBaseChangeCompactification k E (j₂ ≫ c₂)

local notation "KE₁" => Scheme.functionField ZE₁

local notation "KE₂" => Scheme.functionField ZE₂

local notation "mE₁" => Inertia.openSourceBoundaryModulus cE₁ jE₁

local notation "mE₂" => Inertia.openSourceBoundaryModulus cE₂ jE₂

local notation "R₁" =>
  localAbsoluteAbelianProfinite KE₁ ⧸ FunctionField.RayClass.artinRaySubgroup mE₁

local notation "R₂" =>
  localAbsoluteAbelianProfinite KE₂ ⧸ FunctionField.RayClass.artinRaySubgroup mE₂

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The original marked mixed isomorphism retains normalized degree on
the native ray quotients of both constant covers. -/
theorem constantCoverRayEquivOfMarked_degree :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂] (a : R₁),
      FunctionField.RayClass.rayAbelianDegree mE₂
          (constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a) =
        FunctionField.RayClass.rayAbelianDegree mE₁ a := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ a
  let _ : Fintype E := Fintype.ofFinite E
  let _ : IsAlgClosed κ := IsAlgClosure.isAlgClosed E
  let A₁ := constantCoverRayTameAbelianEquiv k κ E c₁ j₁ Ω₁
  let A₂ := constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂
  let e := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  have h :
      TopologicalAbelianization.map πE₂ (A₂ (e a)) =
        TopologicalAbelianization.map πE₁ (A₁ a) := by
    have hmark := originalAbelianEquivOfMarked_over_base
      sigma πE₁ πE₂ ΦE hΦE (A₁ a)
    change TopologicalAbelianization.map πE₂
      (constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ (A₁ a)) = _
      at hmark
    exact (congrArg (TopologicalAbelianization.map πE₂)
      (constantCoverRayEquivOfMarked_tameAbelian k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a)).trans
        hmark
  exact (constantCoverRayTameAbelianEquiv_degree k κ E c₂ j₂ Ω₂ (e a)).symm.trans
    ((congrArg (TopologicalAbelianization.lift (residueAbsoluteDegreeIn E κ)) h).trans
      (constantCoverRayTameAbelianEquiv_degree k κ E c₁ j₁ Ω₁ a))

include hΦ in
/-- The original marked constant-cover ray map restricts to the kernel of
normalized degree. -/
def constantCoverRayDegreeZeroEquivOfMarked :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
      (FunctionField.RayClass.rayAbelianDegree mE₁).ker ≃*
        (FunctionField.RayClass.rayAbelianDegree mE₂).ker := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂
  let e := (constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ).toMulEquiv
  let d₁ := FunctionField.RayClass.rayAbelianDegree mE₁
  let d₂ := FunctionField.RayClass.rayAbelianDegree mE₂
  have h (a : R₁) : d₂ (e a) = d₁ a :=
    constantCoverRayEquivOfMarked_degree k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a
  refine
    { toFun := fun a => ⟨e a.val, (h a.val).trans a.property⟩
      invFun := fun b => ⟨e.symm b.val, (h (e.symm b.val)).symm.trans
        ((congrArg d₂ (e.apply_symm_apply b.val)).trans b.property)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val)
      map_mul' := fun a b => Subtype.ext (e.map_mul a.val b.val) }

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The degree-zero map sends the original ray value to its marked image. -/
theorem constantCoverRayDegreeZeroEquivOfMarked_val :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      (a : (FunctionField.RayClass.rayAbelianDegree mE₁).ker),
    (constantCoverRayDegreeZeroEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a).val =
      constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a.val := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ a
  rfl

end NativeMarkedRay
end MarkedNativeConstantCovers

end EtaleFundamentalGroups.Tame
