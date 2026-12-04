module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantCoverArtinTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedConstantCoverRay
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusSeparation

/-! # Norm and restriction under marked ray comparisons -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section MarkedNativeConstantCovers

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

variable (F : IntermediateField k κ) [FiniteDimensional k F]
  [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)

section NativeRayCoherence

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open AlgebraicCurve LocalClassFieldTheory AnabelianGeometry.FiniteField

local notation "KE₁" =>
  Scheme.functionField (constantBaseChangeCompactification k E (j₁ ≫ c₁))

local notation "KE₂" =>
  Scheme.functionField (constantBaseChangeCompactification k E (j₂ ≫ c₂))

local notation "KF₁" =>
  Scheme.functionField (constantBaseChangeCompactification k F (j₁ ≫ c₁))

local notation "KF₂" =>
  Scheme.functionField (constantBaseChangeCompactification k F (j₂ ≫ c₂))

local notation "cF₁" => constantBaseChangeCompactificationStructure k F c₁

local notation "cF₂" => constantBaseChangeCompactificationStructure k F c₂

local notation "jF₁" => constantBaseChangeOpen k F c₁ j₁

local notation "jF₂" => constantBaseChangeOpen k F c₂ j₂

local notation "mE₁" => Inertia.openSourceBoundaryModulus cE₁ jE₁

/-- Transport one evaluation of an abelian square along the four native
ray equivalences. -/
private theorem raySquareOfAbelianSquare
    {X₁ X₂ Y₁ Y₂ P₁ P₂ Q₁ Q₂ : Type*}
    (A₁ : X₁ ≃ P₁) (A₂ : X₂ ≃ P₂) (B₁ : Y₁ ≃ Q₁) (B₂ : Y₂ ≃ Q₂)
    (e : P₁ → P₂) (f : Q₁ → Q₂) (t₁ : P₁ → Q₁) (t₂ : P₂ → Q₂)
    (x : X₁) (h : f (t₁ (A₁ x)) = t₂ (e (A₁ x))) :
    B₂.symm (f (B₁ (B₁.symm (t₁ (A₁ x))))) =
      B₂.symm (t₂ (A₂ (A₂.symm (e (A₁ x))))) := by
  rw [B₁.apply_symm_apply, A₂.apply_symm_apply, h]

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The SAME original marked mixed map commutes with actual ray transfer
between original native constant stages. Both ray maps and both transfers
were constructed from the original geometry; no coherence input is used. -/
theorem constantCoverRayEquivOfMarked_transfer :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
    let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      [Algebra (RatFunc F) KF₁] [IsScalarTower F (RatFunc F) KF₁]
      [FunctionField F KF₁] [HasPrincipalDivisors F KF₁]
      [Algebra (RatFunc F) KF₂] [IsScalarTower F (RatFunc F) KF₂]
      [FunctionField F KF₂] [HasPrincipalDivisors F KF₂]
      (a : localAbsoluteAbelianProfinite KE₁ ⧸
        FunctionField.RayClass.artinRaySubgroup mE₁),
    constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (constantCoverRayTransfer k κ E c₁ j₁ Ω₁ F hEF a) =
      constantCoverRayTransfer k κ E c₂ j₂ Ω₂ F hEF
        (constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a) := by
  intro finiteE finiteF coefficientE₁ coefficientE₂ coefficientF₁ coefficientF₂
    rationalE₁ towerE₁ functionFieldE₁ principalE₁
    rationalE₂ towerE₂ functionFieldE₂ principalE₂
    rationalF₁ towerF₁ functionFieldF₁ principalF₁
    rationalF₂ towerF₂ functionFieldF₂ principalF₂ a
  let A₁ := constantCoverRayTameAbelianEquiv k κ E c₁ j₁ Ω₁
  let A₂ := constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂
  let B₁ := constantCoverRayTameAbelianEquiv k κ F c₁ j₁ Ω₁
  let B₂ := constantCoverRayTameAbelianEquiv k κ F c₂ j₂ Ω₂
  let e := constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let f := constantCoverAbelianEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let t₁ := constantCoverTameTransfer k κ E c₁ j₁ Ω₁ F hEF
  let t₂ := constantCoverTameTransfer k κ E c₂ j₂ Ω₂ F hEF
  have square := constantCoverAbelianEquivOfMarked_transfer
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ F hEF (A₁ a)
  exact raySquareOfAbelianSquare A₁.toEquiv A₂.toEquiv B₁.toEquiv B₂.toEquiv
    e f t₁ t₂ a square

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The SAME original marked mixed map commutes with the actual norm maps
between original native constant stages. This is the inclusion square on
the original arithmetic preimages, transported through the proved ray comparisons. -/
theorem constantCoverRayEquivOfMarked_norm :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
    let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      [Algebra (RatFunc F) KF₁] [IsScalarTower F (RatFunc F) KF₁]
      [FunctionField F KF₁] [HasPrincipalDivisors F KF₁]
      [Algebra (RatFunc F) KF₂] [IsScalarTower F (RatFunc F) KF₂]
      [FunctionField F KF₂] [HasPrincipalDivisors F KF₂]
      (a : localAbsoluteAbelianProfinite KF₁ ⧸
        FunctionField.RayClass.artinRaySubgroup (Inertia.openSourceBoundaryModulus cF₁ jF₁)),
    constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (constantCoverRayNorm k κ E c₁ j₁ Ω₁ F hEF a) =
      constantCoverRayNorm k κ E c₂ j₂ Ω₂ F hEF
        (constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a) := by
  intro finiteE finiteF coefficientE₁ coefficientE₂ coefficientF₁ coefficientF₂
    rationalE₁ towerE₁ functionFieldE₁ principalE₁
    rationalE₂ towerE₂ functionFieldE₂ principalE₂
    rationalF₁ towerF₁ functionFieldF₁ principalF₁
    rationalF₂ towerF₂ functionFieldF₂ principalF₂ a
  let A₁ := constantCoverRayTameAbelianEquiv k κ E c₁ j₁ Ω₁
  let A₂ := constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂
  let B₁ := constantCoverRayTameAbelianEquiv k κ F c₁ j₁ Ω₁
  let B₂ := constantCoverRayTameAbelianEquiv k κ F c₂ j₂ Ω₂
  let e := constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let f := constantCoverAbelianEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let n₁ := TopologicalAbelianization.map (constantCoverTameInclusion k κ E c₁ j₁ Ω₁ F hEF)
  let n₂ := TopologicalAbelianization.map (constantCoverTameInclusion k κ E c₂ j₂ Ω₂ F hEF)
  have square := constantCoverAbelianEquivOfMarked_inclusion
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ F hEF (B₁ a)
  exact raySquareOfAbelianSquare B₁.toEquiv B₂.toEquiv A₁.toEquiv A₂.toEquiv
    f e n₁ n₂ a square

open scoped BigOperators

local notation "r₁" => constantIntermediatePullbackMap k κ E F hEF (j₁ ≫ c₁)
local notation "r₂" => constantIntermediatePullbackMap k κ E F hEF (j₂ ≫ c₂)

local instance markedRayTowerCover_connected {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [GeometricallyConnected f] :
    CategoryTheory.PreGaloisCategory.IsConnected
      (FiniteEtale.mk (constantIntermediatePullbackMap k κ E F hEF f)) := by
  let W := FiniteEtale.mk (constantIntermediatePullbackMap k κ E F hEF f)
  let : ConnectedSpace (constantBaseChangeCompactification k E f) :=
    AnabelianGeometry.ArithmeticIsomorphisms.nestedConstantCover_connected k κ f E
  let : ConnectedSpace W.left :=
    AnabelianGeometry.ArithmeticIsomorphisms.nestedConstantCover_connected k κ f F
  exact isConnected_of_connectedSpace_left W

/-- Transport equality of ray Frobenius elements around a transfer square. -/
private theorem rayFrobenius_eq_of_transferSquare
    {A B C D : Type*} (e : A → B) (f : C → D) (t₁ : A → C) (t₂ : B → D)
    (a : A) (b : B) (c : C) (d d' : D)
    (hE : b = e a) (hF : d = f c) (h₁ : t₁ a = c) (h₂ : t₂ b = d')
    (square : f (t₁ a) = t₂ (e a)) : d = d' :=
  hF.trans ((congrArg f h₁.symm).trans
    (square.trans ((congrArg t₂ hE.symm).trans h₂)))

open FunctionField.RayClass in
/-- Transport the Frobenius value with its proof of being outside the modulus. -/
private theorem rayFrobenius_congr_place
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Finite K] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
    [FunctionField K L] [HasPrincipalDivisors K L]
    (m : FunctionField.RayClass.Modulus K L) {a b : Place K L}
    (h : a = b) (ha : m a = 0) (hb : m b = 0) :
    arithmeticRayFrobenius m a ha = arithmeticRayFrobenius m b hb := by
  subst b
  rfl

open FunctionField.RayClass in
/-- A place extending an interior place remains outside the pulled-back modulus. -/
private theorem constantLift_modulus_eq_zero
    {a b K L : Type*} [Field a] [Field b] [Field K] [Field L]
    [Algebra a b] [Algebra a K] [Algebra a L] [Algebra b L] [Algebra K L]
    [IsScalarTower a b L] [IsScalarTower a K L] [Algebra.IsIntegral a b]
    [FiniteDimensional K L]
    (m : FunctionField.RayClass.Modulus a K) (n : FunctionField.RayClass.Modulus b L)
    (hmod : modulusForgetConstants a b L n = reindexAlongPlaces L m)
    (z : Place b L) {v : Place a K}
    (hz : (z.forgetConstants (K := a)).restrict K = v) (hv : m v = 0) :
    n z = 0 := by
  let z₀ := z.forgetConstants (K := a)
  calc
    n z = modulusForgetConstants a b L n z₀ :=
      (modulusForgetConstants_forgetConstants a b L n z).symm
    _ = reindexAlongPlaces L m z₀ :=
      congrArg (fun w : FunctionField.RayClass.Modulus a L => w z₀) hmod
    _ = m (z₀.restrict K) := reindexAlongPlaces_apply m z₀
    _ = m v := congrArg (fun x : Place a K => m x) hz
    _ = 0 := hv

private theorem place_isRational_of_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x y : Place K L} (h : x = y) (hy : y.IsRational) : x.IsRational :=
  h.symm ▸ hy

private theorem placeImage_eq_of_eq
    {P Q : Type*} (map : P → Q) {x y : P} {v : Q}
    (h : x = y) (hy : map y = v) : map x = v :=
  (congrArg map h).trans hy

section RationalPlaceLift

open FunctionField.RayClass

variable {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "ZF" => constantBaseChangeCompactification k F (j ≫ c)
local notation "KE" => Scheme.functionField ZE
local notation "KF" => Scheme.functionField ZF
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "cF" => constantBaseChangeCompactificationStructure k F c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "jF" => constantBaseChangeOpen k F c j
local notation "mE" => Inertia.openSourceBoundaryModulus cE jE
local notation "mF" => Inertia.openSourceBoundaryModulus cF jF
local notation "r" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- The native transfer formula with a specified rational place below the lift. -/
private theorem constantCoverRayTransfer_at_rationalPlace :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    let m : FunctionField.RayClass.Modulus E KE := mE
    let n : FunctionField.RayClass.Modulus F KF := mF
    ∀ (w : Place F KF) (hw : n w = 0)
      (v : Place E KE) (hv : m v = 0), v.IsRational →
      (w.forgetConstants (K := E)).restrict KE = v →
      constantCoverRayTransfer k κ E c j Ω F hEF (arithmeticRayFrobenius m v hv) =
        arithmeticRayFrobenius n w hw := by
  intro finiteE finiteF coefficientE coefficientF
    rationalE towerE functionFieldE principalE rationalF towerF functionFieldF principalF
    constantAlgebra fieldAlgebra groundAlgebra coefficientTower fieldTower constantIntegral
    finiteField m n w hw v hv hrat hwv
  let T := constantCoverRayTransfer k κ E c j Ω F hEF
  have hwrat := place_isRational_of_eq hwv hrat
  have hbelow := (congrArg (fun a : Place E KE => m a) hwv).trans hv
  have hplace := rayFrobenius_congr_place m hwv.symm hv hbelow
  have htransfer := constantCoverRayTransfer_arithmeticFrobenius k κ E F hEF c j Ω w hw hwrat
  exact (congrArg T hplace).trans htransfer

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosure F κ] [IsSepClosure F κ] in
/-- A rational interior place lifts with the native transfer formula for
its Frobenius. -/
private theorem constantCoverRay_exists_rationalLift :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE]
      [Algebra (RatFunc F) KF] [IsScalarTower F (RatFunc F) KF]
      [FunctionField F KF] [HasPrincipalDivisors F KF],
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE KF := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    have _ : FiniteDimensional KE KF :=
      finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
    let m : FunctionField.RayClass.Modulus E KE := mE
    let n : FunctionField.RayClass.Modulus F KF := mF
    ∀ (v : Place E KE) (hv : m v = 0), v.IsRational →
      ∃ (z : Place F KF) (hz : n z = 0),
        (z.forgetConstants (K := E)).restrict KE = v ∧ z.IsRational ∧
        constantCoverRayTransfer k κ E c j Ω F hEF (arithmeticRayFrobenius m v hv) =
          arithmeticRayFrobenius n z hz := by
  intro finiteE finiteF coefficientE coefficientF
    rationalE towerE functionFieldE principalE rationalF towerF functionFieldF principalF
    constantAlgebra fieldAlgebra groundAlgebra coefficientTower fieldTower constantIntegral
    finiteField m n v hv hrat
  obtain ⟨z, hrestrict, _⟩ :=
    constantCoverSource_existsUnique_rationalPlace_above k κ E F hEF c j v hrat
  have hmod : modulusForgetConstants E F KF n = reindexAlongPlaces KF m :=
    constantCoverSource_boundaryModulus k κ E F hEF c j
  have hz := constantLift_modulus_eq_zero m n hmod z hrestrict.1 hv
  have htransfer := constantCoverRayTransfer_at_rationalPlace
    k κ E F hEF c j Ω z hz v hv hrat hrestrict.1
  exact ⟨z, hz, hrestrict.1, hrestrict.2, htransfer⟩

end RationalPlaceLift

open FunctionField.RayClass in
omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The actual rational-place maps of the SAME original marked isomorphism
commute with restriction in the original constant tower. Target rationality
is a consequence: the target is the unique rational lift of the smaller-stage
image. No correspondence on all closed places or coherence premise is used. -/
theorem constantCoverRayRationalPlaceEquiv_restrict
    (hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    let _ : Algebra F KF₁ := (baseToFunctionField (jF₁ ≫ cF₁)).toAlgebra
    let _ : Algebra F KF₂ := (baseToFunctionField (jF₂ ≫ cF₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      [Algebra (RatFunc F) KF₁] [IsScalarTower F (RatFunc F) KF₁]
      [FunctionField F KF₁] [HasPrincipalDivisors F KF₁]
      [Algebra (RatFunc F) KF₂] [IsScalarTower F (RatFunc F) KF₂]
      [FunctionField F KF₂] [HasPrincipalDivisors F KF₂],
    let eE := constantCoverRayRationalPlaceEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
      hr₁ hr₂ ℓ p hℓ hℓp
    let eF := constantCoverRayRationalPlaceEquiv k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
      hr₁ hr₂ ℓ p hℓ hℓp
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra KE₁ KF₁ := finiteEtaleFunctionFieldAlgebra
      (FiniteEtale.mk r₁)
    let _ : Algebra KE₂ KF₂ := finiteEtaleFunctionFieldAlgebra
      (FiniteEtale.mk r₂)
    let _ : Algebra E KF₁ := ((algebraMap F KF₁).comp (algebraMap E F)).toAlgebra
    let _ : Algebra E KF₂ := ((algebraMap F KF₂).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF₁ := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E F KF₂ := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE₁ KF₁ :=
      constantCoverSource_coefficientTower k κ E F hEF c₁ j₁
    have _ : IsScalarTower E KE₂ KF₂ :=
      constantCoverSource_coefficientTower k κ E F hEF c₂ j₂
    have _ : FiniteDimensional KE₁ KF₁ :=
      finiteDimensional_functionField_of_finiteEtale_isConnected
        (FiniteEtale.mk r₁)
    have _ : FiniteDimensional KE₂ KF₂ :=
      finiteDimensional_functionField_of_finiteEtale_isConnected
        (FiniteEtale.mk r₂)
    let modulusE₁ : FunctionField.RayClass.Modulus E KE₁ := mE₁
    let modulusF₁ : FunctionField.RayClass.Modulus F KF₁ :=
      Inertia.openSourceBoundaryModulus cF₁ jF₁
    ∀ (w : {w : Place F KF₁ // modulusF₁ w = 0 ∧ w.deg = 1})
      (v : {v : Place E KE₁ // modulusE₁ v = 0 ∧ v.deg = 1}),
    (w.val.forgetConstants (K := E)).restrict KE₁ = v.val →
      ((eF w).val.forgetConstants (K := E)).restrict KE₂ = (eE v).val := by
  intro finiteE finiteF coefficientE₁ coefficientE₂ coefficientF₁ coefficientF₂
    rationalE₁ towerE₁ functionFieldE₁ principalE₁
    rationalE₂ towerE₂ functionFieldE₂ principalE₂
    rationalF₁ towerF₁ functionFieldF₁ principalF₁
    rationalF₂ towerF₂ functionFieldF₂ principalF₂
  let ρE := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let ρF := constantCoverRayEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let t₁ := constantCoverRayTransfer k κ E c₁ j₁ Ω₁ F hEF
  let t₂ := constantCoverRayTransfer k κ E c₂ j₂ Ω₂ F hEF
  intro eE eF constantAlgebra
    fieldAlgebra₁ fieldAlgebra₂ groundAlgebra₁ groundAlgebra₂
    coefficientTower₁ coefficientTower₂ fieldTower₁ fieldTower₂ finiteField₁ finiteField₂
    modulusE₁ modulusF₁ w v hv
  let v₂ : Place E KE₂ := (eE v).val
  let w₂ : Place F KF₂ := (eF w).val
  let restrictTarget (a : Place F KF₂) : Place E KE₂ :=
    (a.forgetConstants (K := E)).restrict KE₂
  change restrictTarget w₂ = v₂
  let mE₂ : FunctionField.RayClass.Modulus E KE₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let mF₂ : FunctionField.RayClass.Modulus F KF₂ := Inertia.openSourceBoundaryModulus cF₂ jF₂
  have hrE₂ := ((eE v).val.isRational_iff_deg_eq_one).mpr (eE v).property.2
  have lift := constantCoverRay_exists_rationalLift
    k κ E F hEF c₂ j₂ Ω₂ (eE v).val (eE v).property.1 hrE₂
  obtain ⟨z, hz₀, hz, hzrat, ht₂⟩ := lift
  have hrat := (v.val.isRational_iff_deg_eq_one).mpr v.property.2
  have ht₁ := constantCoverRayTransfer_at_rationalPlace
    k κ E F hEF c₁ j₁ Ω₁ w.val w.property.1 v.val v.property.1 hrat hv
  have hE := constantCoverRayRationalPlaceEquiv_frobenius
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr₁ hr₂ ℓ p hℓ hℓp v
  have hF := constantCoverRayRationalPlaceEquiv_frobenius
    k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr₁ hr₂ ℓ p hℓ hℓp w
  have square := constantCoverRayEquivOfMarked_transfer
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ F hEF
    (arithmeticRayFrobenius modulusE₁ v.val v.property.1)
  have hfrob := rayFrobenius_eq_of_transferSquare ρE ρF t₁ t₂
    (arithmeticRayFrobenius modulusE₁ v.val v.property.1)
    (arithmeticRayFrobenius mE₂ (eE v).val (eE v).property.1)
    (arithmeticRayFrobenius modulusF₁ w.val w.property.1)
    (arithmeticRayFrobenius mF₂ (eF w).val (eF w).property.1)
    (arithmeticRayFrobenius mF₂ z hz₀) hE hF ht₁ ht₂ square
  have hdegree : (z.deg : ℤ) < ∑ a ∈ mF₂.support, (a.deg : ℤ) := by
    rw [(z.isRational_iff_deg_eq_one).mp hzrat]
    exact constantCoverSource_boundaryDegree_gt_one k κ F c₂ j₂ hr₂
  have heq : w₂ = z := eq_of_arithmeticRayFrobenius_eq_of_support_degree
    mF₂ w₂ z (eF w).property.1 hz₀ hdegree hfrob
  exact placeImage_eq_of_eq restrictTarget heq hz

end NativeRayCoherence

end MarkedNativeConstantCovers

end EtaleFundamentalGroups.Tame
