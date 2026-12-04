/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Residue.ExactConstantExtensionDegree
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourcePlaces
public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameAbelianRayComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.NativeRayNorm
public import Nyll.EtaleFundamentalGroups.GaloisCovers.NativeAbelianNormNaturality

/-! # The ray norm to the original constant field -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.Limits AlgebraicCurve FunctionField FunctionField.RayClass

open TopologicalSpace LocalClassFieldTheory ProCGroups.Abelian

open ProCGroups.Abelian.MixedAbelianProSigma

open AnabelianGeometry.ArithmeticIsomorphisms

section RayClosureComparison

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

variable {k : Type u} [Field k] [Finite k]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : X ⟶ C) [IsOpenImmersion j]
  (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosed Ω]

local notation "K₀" => Scheme.functionField X
local notation "p₀" => Scheme.fromSpecStalk X (genericPoint X)
local notation "x₀" => Scheme.genericExtensionMorphism X Ω
local notation "m₀" => Inertia.openSourceBoundaryModulus c j
local notation "R₀" => localAbsoluteAbelianProfinite K₀ ⧸ artinRaySubgroup m₀

/-- The original ray comparison at the generic point specified by the
supplied closure equivalence. -/
noncomputable def rayClassTameAbelianEquivOfClosure
    (e : SeparableClosure K₀ ≃ₐ[K₀] Ω) :
    let : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀],
      R₀ ≃ₜ* TopologicalAbelianization π₁ᵗ(c, j, x₀) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  have hpoint : ξ K₀ Ω ≫ p₀ = x₀ := rfl
  let comparison := fieldSourceClosureFiberIso p₀ e ≪≫ eqToIso (congrArg fiber hpoint)
  exact (rayClassTameAbelianEquiv c j).trans
    (TopologicalAbelianization.congr (tameBasepointChange c j comparison))

/-- The closure comparison on a ray class agrees with the original
absolute source map followed by the original tame projection. -/
theorem rayClassTameAbelianEquivOfClosure_absolute
    (e : SeparableClosure K₀ ≃ₐ[K₀] Ω) :
    let : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀]
      (a : localAbsoluteAbelianProfinite K₀),
      rayClassTameAbelianEquivOfClosure c j Ω e (QuotientGroup.mk' (artinRaySubgroup m₀) a) =
        TopologicalAbelianization.map (tameProjection c j x₀)
          (nativeSourceAbelianHomOfClosure p₀ e a) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors a
  have hpoint : ξ K₀ Ω ≫ p₀ = x₀ := rfl
  let comparison := fieldSourceClosureFiberIso p₀ e ≪≫ eqToIso (congrArg fiber hpoint)
  change TopologicalAbelianization.congr (tameBasepointChange c j comparison)
    (rayClassTameAbelianEquiv c j (QuotientGroup.mk' (artinRaySubgroup m₀) a)) = _
  exact rayClassTameAbelianEquiv_absolute_point_transport c j Ω e x₀ hpoint a

/-- The map on abelian classes is independent of the selected isomorphism
between the two presentations of the separable closure. -/
theorem rayClassTameAbelianEquivOfClosure_eq
    (e e' : SeparableClosure K₀ ≃ₐ[K₀] Ω) :
    let : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀],
      rayClassTameAbelianEquivOfClosure c j Ω e = rayClassTameAbelianEquivOfClosure c j Ω e' := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup m₀) z
  rw [rayClassTameAbelianEquivOfClosure_absolute, rayClassTameAbelianEquivOfClosure_absolute,
    nativeSourceAbelianHomOfClosure_eq p₀ e e']

end RayClosureComparison

section OriginalNativeNorm

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    (E : IntermediateField k κ) [FiniteDimensional k E]
    [IsAlgClosure E κ] [IsSepClosure E κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] (j : X ⟶ C) [IsOpenImmersion j]
    [GeometricallyConnected (j ≫ c)]

local notation "WE" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale X)
  (AlgebraicGeometry.FiniteEtale.pullback (j ≫ c)) (originalConstantFieldCover k E)

local notation "K₀" => Scheme.functionField X

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)

local notation "KE" => AlgebraicGeometry.Scheme.functionField ZE

local notation "prE" => Limits.pullback.snd (Spec.algebraMap k E) (j ≫ c)

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "m₀" => Inertia.openSourceBoundaryModulus c j

local notation "mE" => Inertia.openSourceBoundaryModulus cE jE

local notation "R₀" => localAbsoluteAbelianProfinite K₀ ⧸ artinRaySubgroup m₀

local notation "RE" => localAbsoluteAbelianProfinite KE ⧸ artinRaySubgroup mE

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c] [IsOpenImmersion j]
  [GeometricallyConnected (j ≫ c)] in
private theorem originalRayCover_isPullback :
    IsPullback prE (jE ≫ cE) (j ≫ c) (Spec.algebraMap k E) := by
  have hbase : jE ≫ cE = Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c) :=
    constantBaseChangeOpen_structure k E c j
  exact (congrArg (fun q : ZE ⟶ Spec (.of E) =>
      IsPullback prE q (j ≫ c) (Spec.algebraMap k E)) hbase).mpr
      (IsPullback.of_hasPullback (Spec.algebraMap k E) (j ≫ c)).flip

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c] [IsOpenImmersion j] in
/-- The actual original covering-field map respects the original finite
constants and the new constants of this same finite constant cover. -/
theorem constantCoverSource_originalCoefficientTower :
    let _ : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra K₀ KE := finiteEtaleFunctionFieldAlgebra WE
    let _ : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
    IsScalarTower k K₀ KE := by
  intro originalAlgebra coefficient fieldAlgebra groundAlgebra
  let : IsIntegral (Limits.pullback (Spec.algebraMap k E) (j ≫ c) : Scheme.{u}) :=
    constantBaseChangeCompactification_isIntegral k E (j ≫ c)
  have hsq := originalRayCover_isPullback k κ E c j
  exact IsScalarTower.of_algebraMap_eq (fun a =>
    (functionFieldMap_constantPullback_commutes (j ≫ c) prE (jE ≫ cE) hsq
      (finiteEtale_hom_denseRange_of_isConnected WE) a).symm)

omit [Finite k] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsLocallyNoetherian X] in
/-- The actual reduced boundary at a finite constant stage is the
original boundary pulled through the original covering-field map. -/
theorem constantCoverSource_originalBoundaryModulus :
    let _ : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra K₀ KE := finiteEtaleFunctionFieldAlgebra WE
    let _ : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
    have _ : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower k K₀ KE := constantCoverSource_originalCoefficientTower k κ E c j
    have _ : FiniteDimensional K₀ KE :=
      finiteDimensional_functionField_of_finiteEtale_isConnected WE
    modulusForgetConstants k E KE mE = reindexAlongPlaces KE m₀ := by
  intro originalAlgebra coefficient fieldAlgebra groundAlgebra coefficientTower fieldTower
    finiteField
  classical
  apply Finsupp.ext
  intro v
  rw [modulusForgetConstants_apply, reindexAlongPlaces_apply,
    Inertia.openSourceBoundaryModulus_apply, Inertia.openSourceBoundaryModulus_apply,
    constantCoverSource_original_boundary_restrict]
  have hv : (v.extendConstants E).forgetConstants (K := k) = v := Place.ext rfl
  rw [hv]

variable (Ω : Type u) [Field Ω] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosed Ω]

local notation "x₀" => Scheme.genericExtensionMorphism X Ω

local notation "xE" => arithmeticConstantFieldLift k E κ (j ≫ c) x₀

local notation "π₀" => tameArithmeticProjection k κ c j x₀

local notation "G" => nativeConstantCoverFixingGroup k κ E

local notation "H" => arithmeticPreimage π₀ G

local notation "I" => constantCoverTameEquivArithmeticPreimage k κ E c j Ω

local notation "T₀" => π₁ᵗ(c, j, x₀)

local notation "TE" => π₁ᵗ(cE, jE, xE)

local notation "e₀" => IsSepClosure.equiv K₀ (SeparableClosure K₀) Ω

/-- The native ray norm from a finite constant stage to the original
curve, retaining its actual supplied closure and covering inclusion. -/
noncomputable def constantCoverOriginalRayNorm :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀]
      [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE], RE →ₜ* R₀ := by
  intro finiteE originalAlgebra coefficient rational₀ tower₀ functionField₀ principal₀
    rationalE towerE functionFieldE principalE
  exact (ContinuousMonoidHom.toContinuousMonoidHom
    (rayClassTameAbelianEquivOfClosure c j Ω e₀).symm).comp
      ((TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H).toSubgroup)).comp
        ((ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr I)).comp
          (ContinuousMonoidHom.toContinuousMonoidHom
            (constantCoverRayTameAbelianEquiv k κ E c j Ω))))

omit [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- On the full original tame abelianization this norm is the literal
arithmetic-preimage inclusion, with the native ray comparison unchanged. -/
theorem constantCoverOriginalRayNorm_tameAbelian :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀]
      [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE] (a : RE),
    rayClassTameAbelianEquivOfClosure c j Ω e₀
        (constantCoverOriginalRayNorm k κ E c j Ω a) =
      TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H).toSubgroup)
        (TopologicalAbelianization.congr I
          (constantCoverRayTameAbelianEquiv k κ E c j Ω a)) := by
  intro finiteE originalAlgebra coefficient rational₀ tower₀ functionField₀ principal₀
    rationalE towerE functionFieldE principalE a
  exact (rayClassTameAbelianEquivOfClosure c j Ω e₀).apply_symm_apply _

omit [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- Every absolute representative of the original finite constant-cover
field is mapped by actual absolute Galois restriction to the original field. -/
theorem constantCoverOriginalRayNorm_mk :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀]
      [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Algebra K₀ KE := finiteEtaleFunctionFieldAlgebra WE
    ∀ a : localAbsoluteAbelianProfinite KE,
    constantCoverOriginalRayNorm k κ E c j Ω (QuotientGroup.mk' (artinRaySubgroup mE) a) =
      QuotientGroup.mk' (artinRaySubgroup m₀)
        (nativeAbsoluteAbelianMap (algebraMap K₀ KE) a) := by
  intro finiteE originalAlgebra coefficient rational₀ tower₀ functionField₀ principal₀
    rationalE towerE functionFieldE principalE fieldAlgebra a
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  have : IsScalarTower K₀ KE Ω := IsScalarTower.of_algebraMap_eq'
    (constantCoverSourceEmbedding_original k κ E c j Ω).symm
  have : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
  let eE := IsSepClosure.equiv KE (SeparableClosure KE) Ω
  let p₀ := X.fromSpecStalk (genericPoint X)
  let pE := (WE).left.fromSpecStalk (genericPoint (WE).left)
  have hp₀ : ξ K₀ Ω ≫ p₀ = x₀ := rfl
  have hpE : ξ KE Ω ≫ pE = xE := constantCoverSourceEmbedding_spec k κ E c j Ω
  let projection : ZE ⟶ X := prE
  have hpoint : xE ≫ projection = x₀ :=
    arithmeticConstantFieldLift_comp k E κ (j ≫ c) x₀
  let i := pointedFundamentalGroupHom projection xE x₀ hpoint
  have hsource := nativeSourceAbelianHomOfClosure_naturality_at
    projection p₀ pE e₀ eE x₀ xE hp₀ hpE hpoint a
  have hprojection (z : TopologicalAbelianization π₁ᵉᵗ(xE)) :
      TopologicalAbelianization.map (ContinuousMonoidHom.subtype (H).toSubgroup)
          (TopologicalAbelianization.congr I
            (TopologicalAbelianization.map (tameProjection cE jE xE) z)) =
        TopologicalAbelianization.map (tameProjection c j x₀)
          (TopologicalAbelianization.map i z) := by
    obtain ⟨γ, rfl⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(xE) z
    change TopologicalAbelianization.mk T₀ (I (tameProjection cE jE xE γ)).val =
      TopologicalAbelianization.mk T₀ (tameProjection c j x₀ (i γ))
    exact congrArg (TopologicalAbelianization.mk T₀)
      (constantCoverTameEquivArithmeticPreimage_coe k κ E c j Ω γ)
  apply (rayClassTameAbelianEquivOfClosure c j Ω e₀).injective
  rw [constantCoverOriginalRayNorm_tameAbelian, constantCoverRayTameAbelianEquiv_absolute,
    rayClassTameAbelianEquivOfClosure_absolute]
  exact (hprojection (hpE ▸ nativeSourceAbelianHomOfClosure pE eE a)).trans
    (congrArg (TopologicalAbelianization.map (tameProjection c j x₀)) hsource)

omit [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- The original native norm sends each upstairs interior Frobenius to
the exact residue-degree power of the original downstairs Frobenius. -/
theorem constantCoverOriginalRayNorm_arithmeticFrobenius :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀]
      [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Algebra K₀ KE := finiteEtaleFunctionFieldAlgebra WE
    let _ : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
    have _ : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower k K₀ KE := constantCoverSource_originalCoefficientTower k κ E c j
    have _ : FiniteDimensional K₀ KE :=
      finiteDimensional_functionField_of_finiteEtale_isConnected WE
    have hmod : modulusForgetConstants k E KE mE = reindexAlongPlaces KE m₀ :=
      constantCoverSource_originalBoundaryModulus k κ E c j
    ∀ (w : Place E KE) (hw : mE w = 0),
    have hv : m₀ ((w.forgetConstants (K := k)).restrict K₀) = 0 :=
      (congrArg (fun m : FunctionField.RayClass.Modulus k KE =>
        m (w.forgetConstants (K := k))) hmod).symm.trans
        ((modulusForgetConstants_forgetConstants k E KE mE w).trans hw)
    constantCoverOriginalRayNorm k κ E c j Ω (arithmeticRayFrobenius mE w hw) =
      arithmeticRayFrobenius m₀ ((w.forgetConstants (K := k)).restrict K₀) hv ^
        (w.forgetConstants (K := k)).inertiaDeg K₀ := by
  intro finiteE originalAlgebra coefficient rational₀ tower₀ functionField₀ principal₀
    rationalE towerE functionFieldE principalE fieldAlgebra groundAlgebra
    coefficientTower fieldTower finiteField hmod w hw hv
  let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K₀ KE
  let : Algebra (RatFunc k) KE := presentation.val
  have : IsScalarTower k (RatFunc k) KE := presentation.property.1
  have : FunctionField k KE := presentation.property.2
  have : HasPrincipalDivisors k KE := FunctionField.hasPrincipalDivisors_of_extendedConstants k E KE
  let : IsIntegral (Limits.pullback (Spec.algebraMap k E) (j ≫ c) : Scheme.{u}) :=
    constantBaseChangeCompactification_isIntegral k E (j ≫ c)
  have hsq := originalRayCover_isPullback k κ E c j
  have hgen := constantPullback_functionField_isIntegral_and_adjoin
    (j ≫ c) prE (jE ≫ cE) hsq (finiteEtale_hom_denseRange_of_isConnected WE)
  have hAdjoin : Algebra.adjoin K₀ (Set.range (algebraMap E KE)) = ⊤ := hgen.2
  have hIntegral : Algebra.IsIntegral K₀ KE := hgen.1
  have he (z : Place k KE) : z.ramificationIndex K₀ = 1 := by
    have h := @Place.ramificationIndex_forgetConstants_eq_one_of_adjoin_range_eq_top k E K₀ KE
      inferInstance inferInstance inferInstance inferInstance
      inferInstance coefficient groundAlgebra coefficientTower originalAlgebra fieldAlgebra
      fieldTower inferInstance inferInstance hIntegral hAdjoin (z.extendConstants E)
    have hz : (z.extendConstants E).forgetConstants (K := k) = z := Place.ext rfl
    rwa [hz] at h
  have hmod' : pullbackDivisor KE m₀ = modulusForgetConstants k E KE mE :=
    (pullbackDivisor_eq_reindexAlongPlaces_of_unramified m₀ he).trans hmod.symm
  have hquot : artinRaySubgroup (pullbackDivisor KE m₀) = artinRaySubgroup mE :=
    (congrArg artinRaySubgroup hmod').trans
      (artinRaySubgroup_modulusForgetConstants k E KE mE
        (Inertia.openSourceBoundaryModulus_le_one cE jE))
  have hnorm (z : localAbsoluteAbelianProfinite KE ⧸
      artinRaySubgroup (pullbackDivisor KE m₀)) :
      constantCoverOriginalRayNorm k κ E c j Ω
          (QuotientGroup.quotientMulEquivOfEq hquot z) = nativeRayNorm m₀ z := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (artinRaySubgroup (pullbackDivisor KE m₀)) z
    have hclass : QuotientGroup.quotientMulEquivOfEq hquot
        (QuotientGroup.mk' (artinRaySubgroup (pullbackDivisor KE m₀)) a) =
        QuotientGroup.mk' (artinRaySubgroup mE) a :=
      QuotientGroup.quotientMulEquivOfEq_mk hquot a
    rw [hclass, constantCoverOriginalRayNorm_mk, nativeRayNorm_mk]
  have hchange (m : FunctionField.RayClass.Modulus k KE) (hm : m = modulusForgetConstants k E KE mE)
      (hz : m (w.forgetConstants (K := k)) = 0) :
      QuotientGroup.quotientMulEquivOfEq
          ((congrArg artinRaySubgroup hm).trans
            (artinRaySubgroup_modulusForgetConstants k E KE mE
              (Inertia.openSourceBoundaryModulus_le_one cE jE)))
        (arithmeticRayFrobenius m (w.forgetConstants (K := k)) hz) =
      arithmeticRayFrobenius mE w hw := by
    subst m
    exact rayForgetConstantsEquiv_arithmeticFrobenius k E KE mE
      (Inertia.openSourceBoundaryModulus_le_one cE jE) w hw
  have hz : pullbackDivisor KE m₀ (w.forgetConstants (K := k)) = 0 := by
    rw [pullbackDivisor_apply, hv, mul_zero]
  calc
    constantCoverOriginalRayNorm k κ E c j Ω (arithmeticRayFrobenius mE w hw) =
        constantCoverOriginalRayNorm k κ E c j Ω
          (QuotientGroup.quotientMulEquivOfEq hquot
            (arithmeticRayFrobenius (pullbackDivisor KE m₀)
              (w.forgetConstants (K := k)) hz)) :=
      congrArg (constantCoverOriginalRayNorm k κ E c j Ω) (hchange _ hmod' hz).symm
    _ = nativeRayNorm m₀ (arithmeticRayFrobenius (pullbackDivisor KE m₀)
        (w.forgetConstants (K := k)) hz) := hnorm _
    _ = arithmeticRayFrobenius m₀ ((w.forgetConstants (K := k)).restrict K₀) hv ^
        (w.forgetConstants (K := k)).inertiaDeg K₀ :=
      nativeRayNorm_arithmeticFrobenius m₀ (w.forgetConstants (K := k)) hv

omit [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- A constant extension of exactly the original residue degree makes
its upstairs point rational and sends its Frobenius to the original
Frobenius without cancellation of any power. -/
theorem constantCoverOriginalRayNorm_arithmeticFrobenius_of_degree_eq :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra k K₀ := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc k) K₀] [IsScalarTower k (RatFunc k) K₀]
      [FunctionField k K₀] [HasPrincipalDivisors k K₀]
      [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Algebra K₀ KE := finiteEtaleFunctionFieldAlgebra WE
    let _ : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
    have _ : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower k K₀ KE := constantCoverSource_originalCoefficientTower k κ E c j
    have _ : FiniteDimensional K₀ KE :=
      finiteDimensional_functionField_of_finiteEtale_isConnected WE
    have hmod : modulusForgetConstants k E KE mE = reindexAlongPlaces KE m₀ :=
      constantCoverSource_originalBoundaryModulus k κ E c j
    ∀ (w : Place E KE) (hw : mE w = 0),
    Module.finrank k E = ((w.forgetConstants (K := k)).restrict K₀).deg →
    have hv : m₀ ((w.forgetConstants (K := k)).restrict K₀) = 0 :=
      (congrArg (fun m : FunctionField.RayClass.Modulus k KE =>
        m (w.forgetConstants (K := k))) hmod).symm.trans
        ((modulusForgetConstants_forgetConstants k E KE mE w).trans hw)
    w.IsRational ∧
      constantCoverOriginalRayNorm k κ E c j Ω (arithmeticRayFrobenius mE w hw) =
        arithmeticRayFrobenius m₀ ((w.forgetConstants (K := k)).restrict K₀) hv := by
  intro finiteE originalAlgebra coefficient rational₀ tower₀ functionField₀ principal₀
    rationalE towerE functionFieldE principalE fieldAlgebra groundAlgebra
    coefficientTower fieldTower finiteField hmod w hw hdegree hv
  have hSeparable : Algebra.IsSeparable K₀ KE :=
    isSeparable_functionField_of_finiteEtale_isConnected WE
  have hCurve : IsCurveOver k K₀ := FunctionField.isCurveOver k K₀
  let : IsIntegral (Limits.pullback (Spec.algebraMap k E) (j ≫ c) : Scheme.{u}) :=
    constantBaseChangeCompactification_isIntegral k E (j ≫ c)
  have hsq := originalRayCover_isPullback k κ E c j
  have hgen := constantPullback_functionField_isIntegral_and_adjoin
    (j ≫ c) prE (jE ≫ cE) hsq (finiteEtale_hom_denseRange_of_isConnected WE)
  have hAdjoin : Algebra.adjoin K₀ (Set.range (algebraMap E KE)) = ⊤ := hgen.2
  have hf := @Place.inertiaDeg_eq_one_of_constantExtension_degree_eq k E K₀ KE
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance originalAlgebra groundAlgebra coefficient fieldAlgebra
    coefficientTower fieldTower inferInstance finiteField hSeparable hCurve hAdjoin w hdegree
  have hRational := @Place.isRational_of_constantExtension_degree_dvd k E K₀ KE
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance originalAlgebra groundAlgebra coefficient fieldAlgebra
    coefficientTower fieldTower inferInstance finiteField hSeparable hCurve
    hAdjoin w (dvd_of_eq hdegree.symm)
  refine ⟨hRational, ?_⟩
  simpa only [hf, pow_one] using
    constantCoverOriginalRayNorm_arithmeticFrobenius k κ E c j Ω w hw

end OriginalNativeNorm

end EtaleFundamentalGroups.Tame
