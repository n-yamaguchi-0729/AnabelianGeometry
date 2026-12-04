module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MarkedOuterGeometricAbelianization
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedQuotientComparison
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeometricRayTransfer
public import Nyll.AnabelianGeometry.FiniteField.RayClass.MarkedRationalPointExistence
public import Nyll.AnabelianGeometry.FiniteField.RayClass.OriginalRayNorm
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison

/-! # Marked isomorphisms on ray groups and rational places -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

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

local notation "TE₁" => π₁ᵗ(cE₁, jE₁, xE₁)

local notation "TE₂" => π₁ᵗ(cE₂, jE₂, xE₂)

local notation "πE₁" => tameArithmeticProjection E κ cE₁ jE₁ xE₁

local notation "πE₂" => tameArithmeticProjection E κ cE₂ jE₂ xE₂

local notation "GE" =>
  AnabelianGeometry.ArithmeticIsomorphisms.nativeConstantCoverFixingGroup k κ E

local notation "IE₁" => constantCoverTameEquivArithmeticPreimage k κ E c₁ j₁ Ω₁

local notation "IE₂" => constantCoverTameEquivArithmeticPreimage k κ E c₂ j₂ Ω₂

local notation "BE₁" => TopologicalAbelianization.congr IE₁

local notation "BE₂" => TopologicalAbelianization.congr IE₂

local notation "FE₁" => constantCoverTameFirstQuotientEquiv k κ E c₁ j₁ Ω₁

local notation "FE₂" => constantCoverTameFirstQuotientEquiv k κ E c₂ j₂ Ω₂

local notation "ME₁" => constantCoverTameMixedQuotientEquiv k κ E c₁ j₁ Ω₁ sigma

local notation "ME₂" => constantCoverTameMixedQuotientEquiv k κ E c₂ j₂ Ω₂ sigma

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

local notation "RM" => arithmeticPreimageEquiv Φ hΦ GE

local notation "RF" => arithmeticPreimageEquiv (firstEquivOfMarked sigma π₁ π₂ Φ hΦ)
  (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ) GE

local notation "RE" => arithmeticPreimageAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ GE

local notation "ΦE" => constantCoverMarkedTameEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ

local notation "hΦE" =>
  constantCoverMarkedTameEquiv_over_base k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ

section NativeMarkedRay

open AlgebraicCurve LocalClassFieldTheory AnabelianGeometry.FiniteField

open scoped BigOperators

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

/-- The SAME original marked mixed isomorphism on the actual native ray
quotients of an original finite constant cover. -/
noncomputable def constantCoverRayEquivOfMarked :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂], R₁ ≃ₜ* R₂ := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂
  exact (constantCoverRayTameAbelianEquiv k κ E c₁ j₁ Ω₁).trans
    ((constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ).trans
      (constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂).symm)

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The native ray comparison has the literal full arithmetic abelian
formula for the original marked map, at its original native fiber points. -/
theorem constantCoverRayEquivOfMarked_tameAbelian :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂] (a : R₁),
    constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂
        (constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a) =
      constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (constantCoverRayTameAbelianEquiv k κ E c₁ j₁ Ω₁ a) := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ a
  exact (constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂).apply_symm_apply _

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The SAME marked mixed map commutes with the actual norm from each
finite constant stage into the original full arithmetic abelianization.
The original base curve is used directly, without a bottom-stage identification. -/
theorem constantCoverRayEquivOfMarked_originalNorm :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k U₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k U₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc k) U₁.functionField] [IsScalarTower k (RatFunc k) U₁.functionField]
      [FunctionField k U₁.functionField] [HasPrincipalDivisors k U₁.functionField]
      [Algebra (RatFunc k) U₂.functionField] [IsScalarTower k (RatFunc k) U₂.functionField]
      [FunctionField k U₂.functionField] [HasPrincipalDivisors k U₂.functionField]
      [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂] (a : R₁),
    originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
        (rayClassTameAbelianEquivOfClosure c₁ j₁ Ω₁
          (IsSepClosure.equiv U₁.functionField (SeparableClosure U₁.functionField) Ω₁)
          (constantCoverOriginalRayNorm k κ E c₁ j₁ Ω₁ a)) =
      rayClassTameAbelianEquivOfClosure c₂ j₂ Ω₂
        (IsSepClosure.equiv U₂.functionField (SeparableClosure U₂.functionField) Ω₂)
        (constantCoverOriginalRayNorm k κ E c₂ j₂ Ω₂
          (constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a)) := by
  intro finiteE original₁ original₂ coefficient₁ coefficient₂
    rational₀₁ tower₀₁ functionField₀₁ principal₀₁ rational₀₂ tower₀₂ functionField₀₂ principal₀₂
    rationalE₁ towerE₁ functionFieldE₁ principalE₁ rationalE₂ towerE₂ functionFieldE₂ principalE₂ a
  rw [constantCoverOriginalRayNorm_tameAbelian, constantCoverOriginalRayNorm_tameAbelian,
    constantCoverRayEquivOfMarked_tameAbelian, constantCoverAbelianEquivOfMarked_preimage]
  exact arithmeticPreimageAbelianEquivOfMarked_subtype sigma π₁ π₂ Φ hΦ GE
    (BE₁ (constantCoverRayTameAbelianEquiv k κ E c₁ j₁ Ω₁ a))

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] in
private theorem nativeConstantCover_geometricallyConnected
    {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) (hf : GeometricallyConnected f) :
    GeometricallyConnected (Limits.pullback.fst (originalConstantFieldCover k E).hom f) :=
  MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom f).flip hf

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The native marked ray map gives the rational-point correspondence at a
finite constant stage where the first-cover comparison applies and ray
Frobenius separates the points of both curves. -/
theorem existsUnique_constantCoverRayRationalPointEquiv_of_geometry
    (hgeometry : (((Set.range jE₁)ᶜ).Nonempty ∧ ((Set.range jE₂)ᶜ).Nonempty) ∨
      (IsIso jE₁ ∧ IsIso jE₂))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
    Function.Injective (fun P => rationalPointRayFrobenius cE₁ jE₁ P) →
    Function.Injective (fun Q => rationalPointRayFrobenius cE₂ jE₂ Q) →
    ∃! e : {P : Spec (.of E) ⟶ ZE₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _} ≃
        {Q : Spec (.of E) ⟶ ZE₂ // Q ≫ (jE₂ ≫ cE₂) = 𝟙 _},
      ∀ P, rationalPointRayFrobenius cE₂ jE₂ (e P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P) := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ hFrob₁ hFrob₂
  have : CharP E p := charP_of_injective_ringHom (algebraMap k E).injective p
  have : IsAlgClosed κ := (inferInstance : IsAlgClosure E κ).isAlgClosed
  have : GeometricallyConnected cE₁ :=
    nativeConstantCover_geometricallyConnected k κ E c₁ inferInstance
  have : GeometricallyConnected cE₂ :=
    nativeConstantCover_geometricallyConnected k κ E c₂ inferInstance
  have : GeometricallyConnected (jE₁ ≫ cE₁) := by
    rw [constantBaseChangeOpen_structure]
    exact nativeConstantCover_geometricallyConnected k κ E (j₁ ≫ c₁) inferInstance
  have : GeometricallyConnected (jE₂ ≫ cE₂) := by
    rw [constantBaseChangeOpen_structure]
    exact nativeConstantCover_geometricallyConnected k κ E (j₂ ≫ c₂) inferInstance
  have : GeometricallyIntegral (jE₁ ≫ cE₁) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (jE₁ ≫ cE₁)
  have : GeometricallyIntegral (jE₂ ≫ cE₂) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (jE₂ ≫ cE₂)
  have : GeometricallyIntegral cE₁ :=
    Smooth.geometricallyIntegral_of_geometricallyConnected cE₁
  have : GeometricallyIntegral cE₂ :=
    Smooth.geometricallyIntegral_of_geometricallyConnected cE₂
  obtain ⟨e, he, he_unique⟩ := existsUnique_markedRayRationalPointEquiv_of_geometry
    κ cE₁ jE₁ cE₂ jE₂ sigma xE₁ xE₂ hgeometry
    (constantCoverSourceFiberIso k κ E c₁ j₁ Ω₁)
    (constantCoverSourceFiberIso k κ E c₂ j₂ Ω₂)
    ΦE hΦE ℓ p hℓ hℓp hFrob₁ hFrob₂
  let compare := constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂
  have hcompare (P) := constantCoverRayEquivOfMarked_tameAbelian
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ (rationalPointRayFrobenius cE₁ jE₁ P)
  refine ⟨e, ?_, ?_⟩
  · intro P
    apply compare.injective
    exact (he P).trans (hcompare P).symm
  · intro e' he'
    apply he_unique e'
    intro P
    exact (congrArg compare (he' P)).trans (hcompare P)

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The original geometric boundary bound gives the unique rational-point
bijection at every native constant stage, without a splitting assumption.
The ray map is the SAME map used by original native covering transfer. -/
theorem existsUnique_constantCoverRayRationalPointEquiv
    (hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
    ∃! e : {P : Spec (.of E) ⟶ ZE₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _} ≃
        {Q : Spec (.of E) ⟶ ZE₂ // Q ≫ (jE₂ ≫ cE₂) = 𝟙 _},
      ∀ P, rationalPointRayFrobenius cE₂ jE₂ (e P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P) := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂
  have hd₁ := constantCoverSource_boundaryDegree_gt_one k κ E c₁ j₁ hr₁
  have hd₂ := constantCoverSource_boundaryDegree_gt_one k κ E c₂ j₂ hr₂
  exact existsUnique_constantCoverRayRationalPointEquiv_of_geometry k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂
    sigma Φ hΦ
    (Or.inl ⟨boundary_nonempty_of_support_degree cE₁ jE₁ hd₁,
      boundary_nonempty_of_support_degree cE₂ jE₂ hd₂⟩)
    ℓ p hℓ hℓp
    (rationalPointRayFrobenius_injective cE₁ jE₁ hd₁)
    (rationalPointRayFrobenius_injective cE₂ jE₂ hd₂)

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The marked Ray correspondence gives the unique rational-point bijection
on the actual finite constant covers of proper positive-genus curves. -/
theorem existsUnique_constantCoverProperRayRationalPointEquiv
    [IsIso j₁] [IsIso j₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    (hg₁ : 0 < SmoothProperCurve.geometricGenus k c₁)
    (hg₂ : 0 < SmoothProperCurve.geometricGenus k c₂)
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
    ∃! e : {P : Spec (.of E) ⟶ ZE₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _} ≃
        {Q : Spec (.of E) ⟶ ZE₂ // Q ≫ (jE₂ ≫ cE₂) = 𝟙 _},
      ∀ P, rationalPointRayFrobenius cE₂ jE₂ (e P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P) := by
  intro finiteConstants coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂
  have : IsAlgClosed κ := (inferInstance : IsAlgClosure E κ).isAlgClosed
  have : GeometricallyIntegral cE₁ :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.fst
      (originalConstantFieldCover k E).hom c₁))
  have : GeometricallyIntegral cE₂ :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.fst
      (originalConstantFieldCover k E).hom c₂))
  have hgE₁ : 0 < SmoothProperCurve.geometricGenus E cE₁ := by
    rw [constantCover_geometricGenus_eq k E κ c₁]
    exact hg₁
  have hgE₂ : 0 < SmoothProperCurve.geometricGenus E cE₂ := by
    rw [constantCover_geometricGenus_eq k E κ c₂]
    exact hg₂
  have hi₁ : IsIso jE₁ :=
    (EtaleFundamentalGroups.coefficientBaseChange_isPullback
      (originalConstantFieldCover k E).hom c₁ j₁).isIso_fst_of_isIso
  have hi₂ : IsIso jE₂ :=
    (EtaleFundamentalGroups.coefficientBaseChange_isPullback
      (originalConstantFieldCover k E).hom c₂ j₂).isIso_fst_of_isIso
  exact existsUnique_constantCoverRayRationalPointEquiv_of_geometry k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂
    sigma Φ hΦ (Or.inr ⟨hi₁, hi₂⟩) ℓ p hℓ hℓp
    (rationalPointRayFrobenius_injective_of_genus_pos cE₁ jE₁ hgE₁)
    (rationalPointRayFrobenius_injective_of_genus_pos cE₂ jE₂ hgE₂)

/-- The same original marked map on the actual degree-one interior places.
The correspondence is selected from the proved rational-point theorem. -/
noncomputable def constantCoverRayRationalPlaceEquiv
    (hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
      {v : Place E KE₁ // mE₁ v = 0 ∧ v.deg = 1} ≃
        {w : Place E KE₂ // mE₂ w = 0 ∧ w.deg = 1} := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂
  let e := (existsUnique_constantCoverRayRationalPointEquiv
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr₁ hr₂ ℓ p hℓ hℓp).exists.choose
  exact (Inertia.rationalPointEquivDegreeOneInteriorPlace cE₁ jE₁).symm.trans
    (e.trans (Inertia.rationalPointEquivDegreeOneInteriorPlace cE₂ jE₂))

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The actual place correspondence preserves literal arithmetic Frobenius
under the same ray map used by the original constant-cover transfer. -/
theorem constantCoverRayRationalPlaceEquiv_frobenius
    (hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
    let e := constantCoverRayRationalPlaceEquiv k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
      hr₁ hr₂ ℓ p hℓ hℓp
    ∀ v, FunctionField.RayClass.arithmeticRayFrobenius mE₂ (e v).val (e v).property.1 =
      constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (FunctionField.RayClass.arithmeticRayFrobenius mE₁ v.val v.property.1) := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ e v
  let h := existsUnique_constantCoverRayRationalPointEquiv
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
    hr₁ hr₂ ℓ p hℓ hℓp
  let A := Inertia.rationalPointEquivDegreeOneInteriorPlace cE₁ jE₁
  change rationalPointRayFrobenius cE₂ jE₂ (h.exists.choose (A.symm v)) = _
  rw [h.exists.choose_spec]
  apply congrArg (constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ)
  change FunctionField.RayClass.arithmeticRayFrobenius mE₁ (A (A.symm v)).val _ = _
  simp only [A.apply_symm_apply]

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The fixed original geometric group projects to every native ray stage
compatibly with the SAME original marked mixed isomorphism. -/
theorem constantCoverRayEquivOfMarked_geometric :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂]
      (a : ProCGroups.Abelian.AbelianProSigmaQuotient Set.univ (π₁).toMonoidHom.ker),
    constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (constantCoverGeometricRayProjection k κ E c₁ j₁ Ω₁ sigma a) =
      constantCoverGeometricRayProjection k κ E c₂ j₂ Ω₂ sigma
        (TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂
          (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
          (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ) a) := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ a
  apply (constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂).injective
  apply (TopologicalAbelianization.congr IE₂).injective
  rw [constantCoverRayEquivOfMarked_tameAbelian,
    constantCoverAbelianEquivOfMarked_preimage,
    constantCoverGeometricRayProjection_preimage,
    constantCoverGeometricRayProjection_preimage]
  exact TwoPrimeSet.arithmeticPreimageAbelianEquivOfMarked_outerUnivGeometric
    sigma π₁ π₂ Φ hΦ GE a

private local instance nativeMarkedFixingGroup_normal : (GE).toSubgroup.Normal := by
  have : Finite E := Module.finite_of_finite k
  have : _root_.IsGalois k E := inferInstance
  exact (inferInstance : E.fixingSubgroup.Normal)

private local instance nativeMarkedPreimage_normal
    {P G : Type*} [Group P] [Group G] [TopologicalSpace P] [TopologicalSpace G]
    (π : P →ₜ* G) (H : OpenSubgroup G) [H.toSubgroup.Normal] :
    (arithmeticPreimage π H).toSubgroup.Normal :=
  (inferInstance : H.toSubgroup.Normal).comap π.toMonoidHom

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [IsNormalIntegral X₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁] [QuasiSeparatedSpace U₁]
  [IsNormalIntegral X₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂] [QuasiSeparatedSpace U₂]
  [IsProper c₁] [GeometricallyConnected c₁] [IsProper c₂] [GeometricallyConnected c₂]
  [GeometricallyConnected (j₂ ≫ c₂)]
  [IsSepClosure U₁.functionField Ω₁] [IsSepClosure U₂.functionField Ω₂] in
/-- The arithmetic marking chooses compatible lifts of the same
coefficient automorphism for both original tame groups. -/
private theorem exists_nativeMarkedCoefficientLifts (γ : Gal(κ/k)) :
    let x₁ := U₁.genericExtensionMorphism Ω₁
    let x₂ := U₂.genericExtensionMorphism Ω₂
    ∃ (g₁ : π₁ᵉᵗ(x₁)) (g₂ : π₁ᵉᵗ(x₂)),
      arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁ g₁ = γ ∧
      arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂ g₂ = γ ∧
      ∀ a : TopologicalAbelianization (arithmeticPreimage π₁ GE),
        RE (TopologicalAbelianization.congr
          (Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π₁ GE).toSubgroup
            ((tameProjection c₁ j₁ x₁ g₁)⁻¹)) a) =
          TopologicalAbelianization.congr
            (Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π₂ GE).toSubgroup
              ((tameProjection c₂ j₂ x₂ g₂)⁻¹)) (RE a) := by
  intro x₁ x₂
  have : T2Space Gal(κ/k) := krullTopology_t2
  have : T1Space Gal(κ/k) := T2Space.t1Space
  have : CompactSpace (π₁).toMonoidHom.ker :=
    ContinuousMonoidHom.compactSpace_ker
      (G := π₁ᵗ(c₁, j₁, U₁.genericExtensionMorphism Ω₁)) (H := Gal(κ/k)) π₁
  have : CompactSpace (π₂).toMonoidHom.ker :=
    ContinuousMonoidHom.compactSpace_ker
      (G := π₁ᵗ(c₂, j₂, U₂.genericExtensionMorphism Ω₂)) (H := Gal(κ/k)) π₂
  obtain ⟨g₁, hg₁⟩ := arithmeticFundamentalGroupHom_surjective
    k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism Ω₁) γ
  let gt := tameProjection c₁ j₁ (U₁.genericExtensionMorphism Ω₁) g₁
  have hgt : π₁ gt = γ :=
    (tameArithmeticProjection_apply_projection k κ c₁ j₁
      (U₁.genericExtensionMorphism Ω₁) g₁).trans hg₁
  obtain ⟨gt₂, hgt₂, hconj⟩ := exists_arithmeticPreimageAbelianEquivOfMarked_conjugation
    sigma π₁ π₂ Φ hΦ gt⁻¹
  obtain ⟨g₂, hg₂⟩ :=
    tameProjection_surjective c₂ j₂ (U₂.genericExtensionMorphism Ω₂) gt₂⁻¹
  have hlabel₂ : arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (U₂.genericExtensionMorphism Ω₂) g₂ = γ := by
    rw [← tameArithmeticProjection_apply_projection k κ c₂ j₂
      (U₂.genericExtensionMorphism Ω₂) g₂, hg₂, map_inv, hgt₂, map_inv, inv_inv, hgt]
  refine ⟨g₁, g₂, hg₁, hlabel₂, ?_⟩
  intro a
  rw [hg₂, inv_inv]
  exact hconj GE a

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- A Frobenius-preserving rational-point correspondence for the native marked
map commutes with every finite coefficient action when these Frobenius
values distinguish the target points. -/
theorem constantCoverRayRationalPointEquiv_coefficient_of_frobenius :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
    ∀ (e : {P : Spec (.of E) ⟶ ZE₁ // P ≫ (jE₁ ≫ cE₁) = 𝟙 _} ≃
        {Q : Spec (.of E) ⟶ ZE₂ // Q ≫ (jE₂ ≫ cE₂) = 𝟙 _}),
      (∀ P, rationalPointRayFrobenius cE₂ jE₂ (e P) =
        constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
          (rationalPointRayFrobenius cE₁ jE₁ P)) →
      Function.Injective (fun Q => rationalPointRayFrobenius cE₂ jE₂ Q) →
    ∀ (γ : Gal(κ/k)) (P : {P : Spec (.of E) ⟶ ZE₁ //
      P ≫ (jE₁ ≫ cE₁) = 𝟙 _}),
      e (constantCoverCoefficientRationalPoint k κ E c₁ j₁ (γ.restrictNormal E) P) =
        constantCoverCoefficientRationalPoint k κ E c₂ j₂ (γ.restrictNormal E) (e P) := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ e he hsep γ P
  let A₁ := constantCoverRayTameAbelianEquiv k κ E c₁ j₁ Ω₁
  let A₂ := constantCoverRayTameAbelianEquiv k κ E c₂ j₂ Ω₂
  let r := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  have htransport (a : R₁) : BE₂ (A₂ (r a)) = RE (BE₁ (A₁ a)) :=
    (congrArg BE₂ (constantCoverRayEquivOfMarked_tameAbelian
      k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ a)).trans
        (constantCoverAbelianEquivOfMarked_preimage k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ (A₁ a))
  obtain ⟨g₁, g₂, hg₁, hlabel₂, hconj⟩ :=
    exists_nativeMarkedCoefficientLifts k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ γ
  have h₁ := constantCoverRayRationalPointFrobenius_conjugation k κ E c₁ j₁ Ω₁ g₁ P
  rw [hg₁] at h₁
  have h₂ := constantCoverRayRationalPointFrobenius_conjugation k κ E c₂ j₂ Ω₂ g₂ (e P)
  rw [hlabel₂] at h₂
  apply hsep
  apply A₂.injective
  apply (BE₂).injective
  let act₂ := TopologicalAbelianization.congr
    (Subgroup.conjNormalContinuousMulEquiv (arithmeticPreimage π₂ GE).toSubgroup
      ((tameProjection c₂ j₂ (U₂.genericExtensionMorphism Ω₂) g₂)⁻¹))
  have hpoint (Q) : BE₂ (A₂ (rationalPointRayFrobenius cE₂ jE₂ (e Q))) =
      RE (BE₁ (A₁ (rationalPointRayFrobenius cE₁ jE₁ Q))) :=
    (congrArg (fun z => BE₂ (A₂ z)) (he Q)).trans
      (htransport (rationalPointRayFrobenius cE₁ jE₁ Q))
  exact (hpoint (constantCoverCoefficientRationalPoint k κ E c₁ j₁ (γ.restrictNormal E) P)).trans
    ((congrArg RE h₁).trans ((hconj _).trans ((congrArg act₂ (hpoint P).symm).trans h₂.symm)))

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The rational-point correspondence reconstructed from the SAME marked
map commutes with every original finite coefficient action. The proof uses
the actual deck action and rational-point Frobenius injectivity before any
function-field or scheme isomorphism is constructed. -/
theorem constantCoverRayRationalPointEquiv_coefficient
    (hr₁ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁))
    (hr₂ : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₂ j₂))
    (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p] (hℓ : ℓ ∈ sigma) (hℓp : ℓ ≠ p) :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
    let _ : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
    ∀ [Algebra (RatFunc E) KE₁] [IsScalarTower E (RatFunc E) KE₁]
      [FunctionField E KE₁] [HasPrincipalDivisors E KE₁]
      [Algebra (RatFunc E) KE₂] [IsScalarTower E (RatFunc E) KE₂]
      [FunctionField E KE₂] [HasPrincipalDivisors E KE₂],
    let e := (existsUnique_constantCoverRayRationalPointEquiv
      k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ hr₁ hr₂ ℓ p hℓ hℓp).exists.choose
    ∀ (γ : Gal(κ/k)) (P : {P : Spec (.of E) ⟶ ZE₁ //
      P ≫ (jE₁ ≫ cE₁) = 𝟙 _}),
      e (constantCoverCoefficientRationalPoint k κ E c₁ j₁ (γ.restrictNormal E) P) =
        constantCoverCoefficientRationalPoint k κ E c₂ j₂ (γ.restrictNormal E) (e P) := by
  intro finiteE coefficient₁ coefficient₂ rational₁ tower₁ functionField₁ principal₁
    rational₂ tower₂ functionField₂ principal₂ e
  have hPoint := (existsUnique_constantCoverRayRationalPointEquiv
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ hr₁ hr₂ ℓ p hℓ hℓp).exists.choose_spec
  have hSep := rationalPointRayFrobenius_injective cE₂ jE₂
    (constantCoverSource_boundaryDegree_gt_one k κ E c₂ j₂ hr₂)
  exact constantCoverRayRationalPointEquiv_coefficient_of_frobenius
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ e hPoint hSep

end NativeMarkedRay

variable (F : IntermediateField k κ) [FiniteDimensional k F]
  [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)

local notation "GF" =>
  AnabelianGeometry.ArithmeticIsomorphisms.nativeConstantCoverFixingGroup k κ F

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [IsAlgClosure F κ] [IsSepClosure F κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))] in
include hEF in
private theorem nativeConstantCoverFixingGroup_mono : GF ≤ GE :=
  IntermediateField.fixingSubgroup_le hEF

local notation "IF₁" => constantCoverTameEquivArithmeticPreimage k κ F c₁ j₁ Ω₁

local notation "IF₂" => constantCoverTameEquivArithmeticPreimage k κ F c₂ j₂ Ω₂

local notation "BF₁" => TopologicalAbelianization.congr IF₁

local notation "BF₂" => TopologicalAbelianization.congr IF₂

local notation "TF₁" => π₁ᵗ(constantBaseChangeCompactificationStructure k F c₁,
  constantBaseChangeOpen k F c₁ j₁,
  arithmeticConstantFieldLift k F κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism Ω₁))

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The same marked mixed map commutes with actual native transfer between
every two original finite constant covers; no transfer or coherence input occurs. -/
theorem constantCoverAbelianEquivOfMarked_transfer
    (z : TopologicalAbelianization TE₁) :
    constantCoverAbelianEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (constantCoverTameTransfer k κ E c₁ j₁ Ω₁ F hEF z) =
      constantCoverTameTransfer k κ E c₂ j₂ Ω₂ F hEF
        (constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z) := by
  apply (BF₂).injective
  rw [constantCoverAbelianEquivOfMarked_preimage,
    constantCoverTameTransfer_preimage, constantCoverTameTransfer_preimage,
    constantCoverAbelianEquivOfMarked_preimage]
  exact arithmeticPreimageAbelianEquivOfMarked_nestedTransfer
    sigma π₁ π₂ Φ hΦ GF GE (nativeConstantCoverFixingGroup_mono k κ E F hEF) (BE₁ z)

omit [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂] in
/-- The actual native covering inclusions commute with the same marked map. -/
theorem constantCoverAbelianEquivOfMarked_inclusion
    (z : TopologicalAbelianization TF₁) :
    constantCoverAbelianEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
        (TopologicalAbelianization.map
          (constantCoverTameInclusion k κ E c₁ j₁ Ω₁ F hEF) z) =
      TopologicalAbelianization.map
        (constantCoverTameInclusion k κ E c₂ j₂ Ω₂ F hEF)
        (constantCoverAbelianEquivOfMarked k κ F c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ z) := by
  apply (BE₂).injective
  rw [constantCoverAbelianEquivOfMarked_preimage,
    constantCoverTameInclusion_abelian_preimage,
    constantCoverTameInclusion_abelian_preimage,
    constantCoverAbelianEquivOfMarked_preimage]
  exact arithmeticPreimageAbelianEquivOfMarked_inclusion
    sigma π₁ π₂ Φ hΦ GF GE (nativeConstantCoverFixingGroup_mono k κ E F hEF) (BF₁ z)

end MarkedNativeConstantCovers

end EtaleFundamentalGroups.Tame
