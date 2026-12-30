module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.AlignedClosedCuspNormalizer
public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedNativeRayRealization
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricFiberAmbientConjugacy
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CommonArithmeticPointGeometricEquiv
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Realization over the original finite field -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u v w z

section FirstQuotientComparison

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

private theorem eq_on_kernel_of_eq_on_range
    {H : Type u} {P : Type v} {Γ : Type w} {Q : Type z} [Group H] [Group P] [Group Γ]
    (π : P →* Γ) (a : H →* P) (f g : P → Q)
    (ha : a.range = π.ker) (heq : ∀ x, f (a x) = g (a x))
    (p : π.ker) : f p.val = g p.val := by
  have hp : p.val ∈ a.range := by rw [ha]; exact p.property
  obtain ⟨x, hx⟩ := hp
  exact (congrArg f hx).symm.trans ((heq x).trans (congrArg g hx))

variable {P P' : Type u} {Γ : Type v} [Group P] [Group P'] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace Γ]
  [IsTopologicalGroup P] [IsTopologicalGroup P'] [T2Space P] [T2Space P']
  [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P'] [CompactSpace P] [CompactSpace P']
  (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (Φ : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma π'.toMonoidHom.ker)
  (hΦ : ∀ a, arithmeticProjection sigma π' (Φ a) = arithmeticProjection sigma π a)

private theorem markedFirstMk_eq_of_geometricAbelianization
    (d : π.toMonoidHom.ker) (d' : π'.toMonoidHom.ker)
    (h : TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π π'
        (TwoPrimeSet.outerUnivEquivOfMixed sigma π π' Φ)
        (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π π' Φ hΦ)
        (AbelianProSigmaQuotient.mk Set.univ π.toMonoidHom.ker d) =
      AbelianProSigmaQuotient.mk Set.univ π'.toMonoidHom.ker d') :
    firstEquivOfMarked sigma π π' Φ hΦ (arithmeticFirstMk π.toMonoidHom.ker d.val) =
      arithmeticFirstMk π'.toMonoidHom.ker d'.val := by
  let Ψ := TwoPrimeSet.outerUnivEquivOfMixed sigma π π' Φ
  let hΨ := TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π π' Φ hΦ
  have hgeo := (TwoPrimeSet.abelianFirstGeometricEquivOfMarked_arithmeticAbelianGeometricEquiv
    sigma Set.univ π π' Ψ hΨ (AbelianProSigmaQuotient.mk Set.univ π.toMonoidHom.ker d)).trans
      (congrArg (TwoPrimeSet.arithmeticAbelianGeometricEquiv sigma Set.univ π') h)
  have hval : arithmeticFirstMk
        (TwoPrimeSet.arithmeticProjection sigma Set.univ π').toMonoidHom.ker
        (Ψ (TwoPrimeSet.arithmeticMk sigma Set.univ π.toMonoidHom.ker d.val)) =
      arithmeticFirstMk
        (TwoPrimeSet.arithmeticProjection sigma Set.univ π').toMonoidHom.ker
        (TwoPrimeSet.arithmeticMk sigma Set.univ π'.toMonoidHom.ker d'.val) :=
    congrArg Subtype.val hgeo
  apply (TwoPrimeSet.outerUnivFirstEquiv sigma π').injective
  have hfirst := TwoPrimeSet.outerUnivFirstEquiv_firstEquivOfMarked
    sigma π π' Φ hΦ (TwoPrimeSet.arithmeticMk sigma Set.univ π.toMonoidHom.ker d.val)
  rw [TwoPrimeSet.outerUnivArithmeticEquiv_apply_mk, firstProjection_apply_mk] at hfirst
  exact hfirst.trans
    (hval.trans (TwoPrimeSet.outerUnivFirstEquiv_apply_mk sigma π' d'.val).symm)

omit [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P'] in
private theorem markedFirstAbelianization_eq_of_originalAbelianization
    (p : P) (p' : P')
    (h : originalAbelianEquivOfMarked sigma π π' Φ hΦ (TopologicalAbelianization.mk P p) =
      TopologicalAbelianization.mk P' p') :
    TopologicalAbelianization.mk (ArithmeticFirstQuotient π'.toMonoidHom.ker)
        (firstEquivOfMarked sigma π π' Φ hΦ (arithmeticFirstMk π.toMonoidHom.ker p)) =
      TopologicalAbelianization.mk (ArithmeticFirstQuotient π'.toMonoidHom.ker)
        (arithmeticFirstMk π'.toMonoidHom.ker p') := by
  apply (arithmeticFirstAbelianizationEquiv π'.toMonoidHom.ker).injective
  rw [arithmeticFirstAbelianizationEquiv_apply_mk, arithmeticFirstAbelianizationEquiv_apply_mk,
    ← originalAbelianEquivOfMarked_apply_mk, arithmeticFirstToAbelianization_apply_mk]
  exact h

end FirstQuotientComparison

section OriginalNativeCuspRayUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

open AlgebraicCurve FunctionField.RayClass LocalClassFieldTheory

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

open TopologicalSpace

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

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

local notation "B₂" => GeometricBoundaryPoint k κ c₂ j₂

local notation "S₁" => OriginalGeometricBoundaryPlace k κ c₁ j₁

local notation "S₂" => OriginalGeometricBoundaryPlace k κ c₂ j₂

local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)

local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)

local notation "Ω₁" => SeparableClosure X₁.functionField

local notation "Ω₂" => SeparableClosure X₂.functionField

local notation "x₁" => X₁.genericExtensionMorphism Ω₁

local notation "x₂" => X₂.genericExtensionMorphism Ω₂

local notation "π₁" => tameArithmeticProjection k κ c₁ j₁ x₁

local notation "π₂" => tameArithmeticProjection k κ c₂ j₂ x₂

open scoped BigOperators

/-- Changing from supplied separable closures to native coordinates preserves
the actual Galois map of the same field isomorphism. -/
private theorem nativeFieldIsoGaloisEquiv_of_suppliedCoordinates
    {K L Supplied₁ Supplied₂ : Type*} [Field K] [Field L] [Field Supplied₁] [Field Supplied₂]
    [Algebra K Supplied₁] [Algebra L Supplied₂]
    (e : K ≃+* L) (A : Supplied₁ ≃+* Supplied₂)
    (e₁ : SeparableClosure K ≃ₐ[K] Supplied₁) (e₂ : SeparableClosure L ≃ₐ[L] Supplied₂)
    (hA : ∀ z, A (algebraMap K Supplied₁ z) = algebraMap L Supplied₂ (e z))
    (γ : Gal(Supplied₁/K)) :
    FunctionField.nativeFieldIsoGaloisEquiv e
        (GaloisCohomology.nativeClosureEquivOfSupplied A e₁ e₂)
        (GaloisCohomology.nativeClosureEquivOfSupplied_algebraMap e A e₁ e₂ hA)
        ((AlgEquiv.autCongr e₁).symm γ) =
      (AlgEquiv.autCongr e₂).symm (GaloisCohomology.suppliedFieldIsoGaloisEquiv e A hA γ) := by
  apply (AlgEquiv.autCongr e₂).injective
  rw [(AlgEquiv.autCongr e₂).apply_symm_apply,
    FunctionField.nativeFieldIsoGaloisEquiv_eq_supplied]
  exact GaloisCohomology.suppliedFieldIsoGaloisEquiv_nativeCoordinates e A e₁ e₂ hA γ

private def NativeGeometricRayProjectionAgreement
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (A : Ω₁ ≃+* Ω₂)
    (E : IntermediateField k κ) [FiniteDimensional k E] : Prop :=
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let y₁ := (Y₁).genericExtensionMorphism Ω₁
    let y₂ := (Y₂).genericExtensionMorphism Ω₂
    let δ₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ y₁ x₁ M₁.overOriginal
    let δ₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ y₂ x₂ M₂.overOriginal
    let p₁ := (Y₁).fromSpecStalk (genericPoint Y₁)
    let p₂ := (Y₂).fromSpecStalk (genericPoint Y₂)
    let q₁ := (AbelianProSigmaQuotient.mk Set.univ (π₁).toMonoidHom.ker).comp
      (δ₁.comp (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁))
    let q₂ := (AbelianProSigmaQuotient.mk Set.univ (π₂).toMonoidHom.ker).comp
      (δ₂.comp (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂))
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂
      (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
      (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)
    ∀ (hA : ∀ z, A (algebraMap (Y₁).functionField Ω₁ z) =
      algebraMap (Y₂).functionField Ω₂ (ψ z)) (γ : Gal(Ω₁/(Y₁).functionField)),
      let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ A hA γ
      have _ : Finite E := Module.finite_of_finite k
      have _ : IsAlgClosure E κ :=
        ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
      have _ : IsSepClosure E κ :=
        ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
      have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
        constantField_specMap_isFiniteEtale k E
      let W₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
      let cE₂ := constantBaseChangeCompactificationStructure k E c₂
      let jE₂ := constantBaseChangeOpen k E c₂ j₂
      let _ : Algebra E W₂.left.functionField := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
      let presentation₂ := constantCoverRayFieldData k κ E c₂ j₂
      let _ : Algebra (RatFunc E) W₂.left.functionField := presentation₂.rational
      have _ := presentation₂.tower
      have _ := presentation₂.functionField
      have _ := presentation₂.principal
      let r := constantCoverGeometricRayProjection k κ E c₂ j₂ Ω₂ sigma
      r (Φab (q₁ γ)) = r (q₂ γ')

/-- Compare the two geometric maps in one actual ray quotient, using the
same supplied closure and its native coordinates. -/
private theorem markedGeometricRayProjection_eq_of_nativeRays
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (hNative : ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E)
    (A : Ω₁ ≃+* Ω₂) (E : IntermediateField k κ) [FiniteDimensional k E] :
    NativeGeometricRayProjectionAgreement k κ c₁ c₂ j₁ j₂ sigma Φ hΦ ψ A E := by
  unfold NativeGeometricRayProjectionAgreement
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ y₁ y₂ δ₁ δ₂ p₁ p₂ q₁ q₂
    Φab hA γ γ' finiteCardE closureE separableE etaleE WE₂ cE₂ jE₂ coefficient₂
    presentation₂ rational₂ tower₂ functionField₂ principal₂ r
  classical
  let WE₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let : Algebra E WE₁.left.functionField := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let presentation₁ := constantCoverRayFieldData k κ E c₁ j₁
  let : Algebra (RatFunc E) WE₁.left.functionField := presentation₁.rational
  have := presentation₁.tower
  have := presentation₁.functionField
  have := presentation₁.principal
  have stages := hNative E
  unfold NativeConstantCoverRayRealization at stages
  obtain ⟨_, e, _, _, he, _, _, _, _, _, _, _, hrep⟩ := stages
  let β₁ := constantCoverGeometricFunctionFieldMap k κ E c₁ j₁
  let β₂ := constantCoverGeometricFunctionFieldMap k κ E c₂ j₂
  let : Algebra WE₁.left.functionField (Y₁).functionField := β₁.toAlgebra
  let : Algebra WE₂.left.functionField (Y₂).functionField := β₂.toAlgebra
  let : Algebra WE₁.left.functionField Ω₁ :=
    (constantCoverSourceEmbedding k κ E c₁ j₁ Ω₁).toAlgebra
  let : Algebra WE₂.left.functionField Ω₂ :=
    (constantCoverSourceEmbedding k κ E c₂ j₂ Ω₂).toAlgebra
  have : IsScalarTower WE₁.left.functionField (Y₁).functionField Ω₁ :=
    IsScalarTower.of_algebraMap_eq
      (TameGenericMarking.constantCoverSourceEmbedding_geometric k κ E c₁ j₁ M₁)
  have : IsScalarTower WE₂.left.functionField (Y₂).functionField Ω₂ :=
    IsScalarTower.of_algebraMap_eq
      (TameGenericMarking.constantCoverSourceEmbedding_geometric k κ E c₂ j₂ M₂)
  have : IsSepClosure WE₁.left.functionField Ω₁ :=
    constantCoverSource_isSepClosure k κ E c₁ j₁ Ω₁
  have : IsSepClosure WE₂.left.functionField Ω₂ :=
    constantCoverSource_isSepClosure k κ E c₂ j₂ Ω₂
  have haE (z : WE₁.left.functionField) :
      A (algebraMap WE₁.left.functionField Ω₁ z) =
        algebraMap WE₂.left.functionField Ω₂ (e z) := by
    calc
      A (algebraMap WE₁.left.functionField Ω₁ z) =
          A (algebraMap (Y₁).functionField Ω₁ (β₁ z)) :=
        congrArg A (TameGenericMarking.constantCoverSourceEmbedding_geometric
          k κ E c₁ j₁ M₁ z)
      _ = algebraMap (Y₂).functionField Ω₂ (ψ (β₁ z)) := hA _
      _ = algebraMap (Y₂).functionField Ω₂ (β₂ (e z)) :=
        congrArg (algebraMap (Y₂).functionField Ω₂) (he z).symm
      _ = algebraMap WE₂.left.functionField Ω₂ (e z) :=
        (TameGenericMarking.constantCoverSourceEmbedding_geometric
          k κ E c₂ j₂ M₂ (e z)).symm
  let e₁ := IsSepClosure.equiv WE₁.left.functionField
    (SeparableClosure WE₁.left.functionField) Ω₁
  let e₂ := IsSepClosure.equiv WE₂.left.functionField
    (SeparableClosure WE₂.left.functionField) Ω₂
  let aE := GaloisCohomology.nativeClosureEquivOfSupplied A e₁ e₂
  have hnative (z : WE₁.left.functionField) :
      aE (algebraMap WE₁.left.functionField (SeparableClosure WE₁.left.functionField) z) =
        algebraMap WE₂.left.functionField (SeparableClosure WE₂.left.functionField) (e z) :=
    GaloisCohomology.nativeClosureEquivOfSupplied_algebraMap e A e₁ e₂ haE z
  let γ₁E := γ.restrictScalars WE₁.left.functionField
  let γ₂E := γ'.restrictScalars WE₂.left.functionField
  have hrestrict : GaloisCohomology.suppliedFieldIsoGaloisEquiv e A haE γ₁E = γ₂E := by
    ext z
    rfl
  have hgal : FunctionField.nativeFieldIsoGaloisEquiv e aE hnative
        ((AlgEquiv.autCongr e₁).symm γ₁E) = (AlgEquiv.autCongr e₂).symm γ₂E := by
    have native := nativeFieldIsoGaloisEquiv_of_suppliedCoordinates e A e₁ e₂ haE γ₁E
    exact native.trans (congrArg (fun g => (AlgEquiv.autCongr e₂).symm g) hrestrict)
  let ρ := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let m₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let m₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let R₁ := constantCoverGeometricRayProjection k κ E c₁ j₁ Ω₁ sigma
  let z₁ := localAbsoluteAbelianizationQuotientMap WE₁.left.functionField
    ((AlgEquiv.autCongr e₁).symm γ₁E)
  let z₂ := localAbsoluteAbelianizationQuotientMap WE₂.left.functionField
    ((AlgEquiv.autCongr e₂).symm γ₂E)
  have hmap := constantCoverRayEquivOfMarked_geometric
    k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ (q₁ γ)
  have hr₁ := TameGenericMarking.constantCoverGeometricRayProjection_galois
    k κ E c₁ j₁ M₁ sigma γ
  have hr₂ := TameGenericMarking.constantCoverGeometricRayProjection_galois
    k κ E c₂ j₂ M₂ sigma γ'
  have hab : FunctionField.nativeFieldIsoAbelianEquiv e aE hnative z₁ = z₂ := by
    have evaluate := FunctionField.nativeFieldIsoAbelianEquiv_mk e aE hnative
      ((AlgEquiv.autCongr e₁).symm γ₁E)
    exact evaluate.trans (congrArg (localAbsoluteAbelianizationQuotientMap WE₂.left.functionField)
      hgal)
  calc
    r (Φab (q₁ γ)) = ρ (R₁ (q₁ γ)) := hmap.symm
    _ = ρ (QuotientGroup.mk' (artinRaySubgroup m₁) z₁) := congrArg ρ hr₁
    _ = QuotientGroup.mk' (artinRaySubgroup m₂)
        (FunctionField.nativeFieldIsoAbelianEquiv e aE hnative z₁) := hrep aE hnative z₁
    _ = QuotientGroup.mk' (artinRaySubgroup m₂) z₂ :=
      congrArg (QuotientGroup.mk' (artinRaySubgroup m₂)) hab
    _ = r (q₂ γ') := hr₂.symm

/-- The actual ray realizations at finite constant stages determine the
full geometric abelian map of the same marked isomorphism. -/
private theorem markedGeometricAbelian_realization_of_nativeRays
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (hNative : ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E)
    (A : Ω₁ ≃+* Ω₂) :
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let y₁ := (Y₁).genericExtensionMorphism Ω₁
    let y₂ := (Y₂).genericExtensionMorphism Ω₂
    let δ₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ y₁ x₁ M₁.overOriginal
    let δ₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ y₂ x₂ M₂.overOriginal
    let p₁ := (Y₁).fromSpecStalk (genericPoint Y₁)
    let p₂ := (Y₂).fromSpecStalk (genericPoint Y₂)
    let q₁ := (AbelianProSigmaQuotient.mk Set.univ (π₁).toMonoidHom.ker).comp
      (δ₁.comp (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁))
    let q₂ := (AbelianProSigmaQuotient.mk Set.univ (π₂).toMonoidHom.ker).comp
      (δ₂.comp (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂))
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂
      (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
      (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)
    ∀ (hA : ∀ z, A (algebraMap (Y₁).functionField Ω₁ z) =
      algebraMap (Y₂).functionField Ω₂ (ψ z)) (γ : Gal(Ω₁/(Y₁).functionField)),
      Φab (q₁ γ) = q₂ (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ A hA γ) := by
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ y₁ y₂ δ₁ δ₂ p₁ p₂ q₁ q₂
    Φab hA γ
  classical
  let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ A hA γ
  let E₀ : IntermediateField k κ := ⊥
  have : FiniteDimensional k E₀ := inferInstance
  have : Finite E₀ := Module.finite_of_finite k
  have : IsAlgClosure E₀ κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E₀⟩
  have : IsSepClosure E₀ κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E₀ κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E₀))) :=
    constantField_specMap_isFiniteEtale k E₀
  apply constantCoverGeometricRayProjection_jointly_injective
    k κ E₀ c₂ j₂ sigma (Φab (q₁ γ)) (q₂ γ')
  intro E finiteE _ finiteCardE closureE separableE etaleE WE₂ cE₂ jE₂ coefficient₂
    pE₂ hpE₂ A₂ rational₂ tower₂ functionField₂ principal₂
  have stage := markedGeometricRayProjection_eq_of_nativeRays k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ σ ψ v hNative A E
  exact stage hA γ

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- The native ray realization on finite constant covers gives the closed
Frobenius values in the original arithmetic abelianization. -/
private theorem originalRayFrobenius_of_nativeStages
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (hNative : ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E) :
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) X₁.functionField] [Algebra (RatFunc k) X₂.functionField]
      [IsScalarTower k (RatFunc k) X₁.functionField] [IsScalarTower k (RatFunc k) X₂.functionField]
      [FunctionField k X₁.functionField] [FunctionField k X₂.functionField]
      [HasPrincipalDivisors k X₁.functionField] [HasPrincipalDivisors k X₂.functionField]
      [IsCurveOver k X₁.functionField] [IsCurveOver k X₂.functionField]
      [Algebra.EssFiniteType k X₁.functionField] [Algebra.EssFiniteType k X₂.functionField],
    let R₁ := TameGenericMarking.originalGeometricPlaceRestrict k κ c₁ j₁ M₁
    let R₂ := TameGenericMarking.originalGeometricPlaceRestrict k κ c₂ j₂ M₂
    let m₀₁ := Inertia.openSourceBoundaryModulus c₁ j₁
    let m₀₂ := Inertia.openSourceBoundaryModulus c₂ j₂
    let e₀₁ := IsSepClosure.equiv X₁.functionField (SeparableClosure X₁.functionField) Ω₁
    let e₀₂ := IsSepClosure.equiv X₂.functionField (SeparableClosure X₂.functionField) Ω₂
    let C₀₁ := rayClassTameAbelianEquivOfClosure c₁ j₁ Ω₁ e₀₁
    let C₀₂ := rayClassTameAbelianEquivOfClosure c₂ j₂ Ω₂ e₀₂
    let Φ₀ := originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
    let ρ₀ := (ContinuousMonoidHom.ofClass C₀₂.symm).comp
      ((ContinuousMonoidHom.ofClass Φ₀).comp
        (ContinuousMonoidHom.ofClass C₀₁))
    ∀ (v₀ : Place k X₁.functionField ≃ Place k X₂.functionField)
      (_ : ∀ P, (v₀ P).deg = P.deg)
      (_ : ∀ W : Place κ (Y₁).functionField, v₀ (R₁ W) = R₂ (v W))
      (hmod₀ : ∀ P, m₀₂ (v₀ P) = m₀₁ P)
      (P : Place k X₁.functionField) (hP : m₀₁ P = 0),
      ρ₀ (arithmeticRayFrobenius m₀₁ P hP) =
        arithmeticRayFrobenius m₀₂ (v₀ P) ((hmod₀ P).trans hP) := by
  intro M₁ M₂ coefficient₁ coefficient₂ rational₁ rational₂ tower₁ tower₂
    field₁ field₂ principal₁ principal₂ curve₁ curve₂ finiteType₁ finiteType₂
    R₁ R₂ m₀₁ m₀₂ e₀₁ e₀₂ C₀₁ C₀₂ Φ₀ ρ₀ v₀ hdeg₀ hrestrict₀ hmod₀ P hP
  classical
  have : Module.Finite k P.ResidueField := IsCurveOver.finite_residueField P
  have : NeZero P.deg := ⟨(Module.finrank_pos (R := k) (M := P.ResidueField)).ne'⟩
  let E := (FunctionField.finiteConstantsInClosure k κ P.deg).toIntermediateField
  have : FiniteDimensional k E := inferInstance
  have hdegree : Module.finrank k E = P.deg :=
    FunctionField.finrank_finiteConstantsInClosure k κ P.deg
  have : Finite E := Module.finite_of_finite k
  have : IsAlgClosure E κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  have : IsSepClosure E κ :=
    ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let WE₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
  let WE₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let KE₁ := WE₁.left.functionField
  let KE₂ := WE₂.left.functionField
  let : Algebra E KE₁ := (baseToFunctionField (jE₁ ≫ cE₁)).toAlgebra
  let : Algebra E KE₂ := (baseToFunctionField (jE₂ ≫ cE₂)).toAlgebra
  let presentation₁ := constantCoverRayFieldData k κ E c₁ j₁
  let presentation₂ := constantCoverRayFieldData k κ E c₂ j₂
  let : Algebra (RatFunc E) KE₁ := presentation₁.rational
  let : Algebra (RatFunc E) KE₂ := presentation₂.rational
  have := presentation₁.tower
  have := presentation₂.tower
  have := presentation₁.functionField
  have := presentation₂.functionField
  have := presentation₁.principal
  have := presentation₂.principal
  have := presentation₁.curve
  have := presentation₂.curve
  have := presentation₁.finiteType
  have := presentation₂.finiteType
  have stages := hNative E
  unfold NativeConstantCoverRayRealization at stages
  obtain ⟨_, _, vE, _, _, _, _, _, _, hrestrictE, hmodE, hfrobE, _⟩ := stages
  let mE₁ := Inertia.openSourceBoundaryModulus cE₁ jE₁
  let mE₂ := Inertia.openSourceBoundaryModulus cE₂ jE₂
  let ρE := constantCoverRayEquivOfMarked k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ
  let : Algebra X₁.functionField KE₁ := finiteEtaleFunctionFieldAlgebra WE₁
  let : Algebra X₂.functionField KE₂ := finiteEtaleFunctionFieldAlgebra WE₂
  let : Algebra k KE₁ := ((algebraMap E KE₁).comp (algebraMap k E)).toAlgebra
  let : Algebra k KE₂ := ((algebraMap E KE₂).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E KE₁ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k E KE₂ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k X₁.functionField KE₁ :=
    constantCoverSource_originalCoefficientTower k κ E c₁ j₁
  have : IsScalarTower k X₂.functionField KE₂ :=
    constantCoverSource_originalCoefficientTower k κ E c₂ j₂
  have : FiniteDimensional X₁.functionField KE₁ :=
    finiteDimensional_functionField_of_finiteEtale_isConnected WE₁
  have : FiniteDimensional X₂.functionField KE₂ :=
    finiteDimensional_functionField_of_finiteEtale_isConnected WE₂
  obtain ⟨W, hW⟩ :=
    TameGenericMarking.originalGeometricPlaceRestrict_surjective k κ c₁ j₁ M₁ P
  let w := constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W
  let z := vE w
  have hwr : (w.forgetConstants (K := k)).restrict X₁.functionField = P :=
    Place.ext ((TameGenericMarking.constantCoverGeometricPlaceRestrict_comap_original
      k κ E c₁ j₁ M₁ W).trans (congrArg Place.toValuationSubring hW))
  have hzr : (z.forgetConstants (K := k)).restrict X₂.functionField = v₀ P := by
    apply Place.ext
    change (vE (constantCoverGeometricPlaceRestrict k κ E c₁ j₁ W)).toValuationSubring.comap
      (algebraMap X₂.functionField KE₂) = (v₀ P).toValuationSubring
    rw [hrestrictE]
    exact (TameGenericMarking.constantCoverGeometricPlaceRestrict_comap_original
      k κ E c₂ j₂ M₂ (v W)).trans
        (congrArg Place.toValuationSubring ((hrestrict₀ W).symm.trans (congrArg v₀ hW)))
  have hmodOriginal₁ : modulusForgetConstants k E KE₁ mE₁ =
      reindexAlongPlaces KE₁ m₀₁ :=
    constantCoverSource_originalBoundaryModulus k κ E c₁ j₁
  have hw : mE₁ w = 0 :=
    ((modulusForgetConstants_forgetConstants k E KE₁ mE₁ w).symm.trans
      (congrArg (fun m : FunctionField.RayClass.Modulus k KE₁ => m (w.forgetConstants (K := k)))
        hmodOriginal₁)).trans ((congrArg m₀₁ hwr).trans hP)
  have hz : mE₂ z = 0 := (hmodE w).trans hw
  have hdegree₁ : Module.finrank k E =
      ((w.forgetConstants (K := k)).restrict X₁.functionField).deg :=
    hdegree.trans (congrArg Place.deg hwr).symm
  have hdegree₂ : Module.finrank k E =
      ((z.forgetConstants (K := k)).restrict X₂.functionField).deg :=
    hdegree.trans ((hdeg₀ P).symm.trans (congrArg Place.deg hzr).symm)
  have hn₁ := (constantCoverOriginalRayNorm_arithmeticFrobenius_of_degree_eq
    k κ E c₁ j₁ Ω₁ w hw hdegree₁).2
  have hn₂ := (constantCoverOriginalRayNorm_arithmeticFrobenius_of_degree_eq
    k κ E c₂ j₂ Ω₂ z hz hdegree₂).2
  have hn₁' : constantCoverOriginalRayNorm k κ E c₁ j₁ Ω₁
      (arithmeticRayFrobenius mE₁ w hw) = arithmeticRayFrobenius m₀₁ P hP := by
    simpa only [hwr] using hn₁
  have hn₂' : constantCoverOriginalRayNorm k κ E c₂ j₂ Ω₂
      (arithmeticRayFrobenius mE₂ z hz) =
        arithmeticRayFrobenius m₀₂ (v₀ P) ((hmod₀ P).trans hP) := by
    simpa only [hzr] using hn₂
  apply C₀₂.injective
  change C₀₂ (C₀₂.symm (Φ₀ (C₀₁ (arithmeticRayFrobenius m₀₁ P hP)))) = _
  rw [C₀₂.apply_symm_apply]
  calc
    Φ₀ (C₀₁ (arithmeticRayFrobenius m₀₁ P hP)) =
        Φ₀ (C₀₁ (constantCoverOriginalRayNorm k κ E c₁ j₁ Ω₁
          (arithmeticRayFrobenius mE₁ w hw))) := congrArg (fun q => Φ₀ (C₀₁ q)) hn₁'.symm
    _ = C₀₂ (constantCoverOriginalRayNorm k κ E c₂ j₂ Ω₂
        (ρE (arithmeticRayFrobenius mE₁ w hw))) :=
      constantCoverRayEquivOfMarked_originalNorm
        k κ E c₁ c₂ j₁ j₂ Ω₁ Ω₂ sigma Φ hΦ (arithmeticRayFrobenius mE₁ w hw)
    _ = C₀₂ (constantCoverOriginalRayNorm k κ E c₂ j₂ Ω₂
        (arithmeticRayFrobenius mE₂ z hz)) :=
      congrArg (fun q => C₀₂ (constantCoverOriginalRayNorm k κ E c₂ j₂ Ω₂ q))
        (hfrobE w hw)
    _ = C₀₂ (arithmeticRayFrobenius m₀₂ (v₀ P) ((hmod₀ P).trans hP)) :=
      congrArg C₀₂ hn₂'

/-- A native absolute Galois representative maps to the abelian class of
the original tame fundamental-group representative. -/
private theorem nativeRayClass_apply_absolute
    {k₀ : Type} [Field k₀] [Finite k₀]
    {C X : Scheme} [IsIntegral C] [IsIntegral X] [IsNormalIntegral X]
    (c : C ⟶ Spec (.of k₀)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : X ⟶ C) [IsOpenImmersion j]
    (e : SeparableClosure X.functionField ≃ₐ[X.functionField] SeparableClosure X.functionField)
    (γ : Gal(SeparableClosure X.functionField/X.functionField)) :
    let _ : Algebra k₀ X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k₀) X.functionField] [IsScalarTower k₀ (RatFunc k₀) X.functionField]
      [FunctionField k₀ X.functionField] [HasPrincipalDivisors k₀ X.functionField],
    let x := X.genericExtensionMorphism (SeparableClosure X.functionField)
    let p := X.fromSpecStalk (genericPoint X)
    let m := Inertia.openSourceBoundaryModulus c j
    rayClassTameAbelianEquivOfClosure c j (SeparableClosure X.functionField) e
        (QuotientGroup.mk' (artinRaySubgroup m) (localAbsoluteAbelianizationQuotientMap _ γ)) =
      TopologicalAbelianization.mk (π₁ᵗ(c, j, x))
        (tameProjection c j x
          (fieldSourceAbsoluteGaloisHom X.functionField
            (SeparableClosure X.functionField) p γ)) := by
  intro coefficient rational tower functionField principal x p m
  let idClosure : SeparableClosure X.functionField ≃ₐ[X.functionField]
      SeparableClosure X.functionField := AlgEquiv.refl
  let z := localAbsoluteAbelianizationQuotientMap X.functionField γ
  have compare := rayClassTameAbelianEquivOfClosure_eq
    c j (SeparableClosure X.functionField) e idClosure
  have evaluate := DFunLike.congr_fun compare (QuotientGroup.mk' (artinRaySubgroup m) z)
  have absolute := rayClassTameAbelianEquivOfClosure_absolute
    c j (SeparableClosure X.functionField) idClosure z
  have source := nativeSourceAbelianHomOfClosure_mk p idClosure γ
  have hid : (AlgEquiv.autCongr idClosure) γ = γ := by
    simp only [idClosure, AlgEquiv.autCongr_refl, MulEquiv.refl_apply]
  let sourceMap := fieldSourceAbsoluteGaloisHom X.functionField (SeparableClosure X.functionField) p
  have sourceClass : nativeSourceAbelianHomOfClosure p idClosure z =
      TopologicalAbelianization.mk (π₁ᵉᵗ(x)) (sourceMap γ) :=
    source.trans (congrArg (fun g => TopologicalAbelianization.mk (π₁ᵉᵗ(x)) (sourceMap g)) hid)
  have mapSource := congrArg (TopologicalAbelianization.map (tameProjection c j x)) sourceClass
  have mapClass := TopologicalAbelianization.map_apply_mk (tameProjection c j x) (sourceMap γ)
  exact evaluate.trans (absolute.trans (mapSource.trans mapClass))

omit [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂] in
/-- Compare the full original arithmetic abelianization through the native
ray realization. This uses the Galois map of the same original field map. -/
private theorem originalAbelianization_realization_of_nativeRays
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (hNative : ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E)
    (ψ₀ : X₁.functionField ≃+* X₂.functionField) (A : Ω₁ ≃+* Ω₂)
    (hA₀ : ∀ z, A (algebraMap X₁.functionField Ω₁ z) =
      algebraMap X₂.functionField Ω₂ (ψ₀ z))
    (uIso : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(x₂)) :
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let R₁ := TameGenericMarking.originalGeometricPlaceRestrict k κ c₁ j₁ M₁
    let R₂ := TameGenericMarking.originalGeometricPlaceRestrict k κ c₂ j₂ M₂
    let p₀₁ := X₁.fromSpecStalk (genericPoint X₁)
    let p₀₂ := X₂.fromSpecStalk (genericPoint X₂)
    ∀ (v₀ : Place k X₁.functionField ≃ Place k X₂.functionField)
      (_ : ∀ P, (v₀ P).toValuationSubring = P.toValuationSubring.comap ψ₀.symm.toRingHom)
      (_ : ∀ P, (v₀ P).deg = P.deg)
      (_ : ∀ W : Place κ (Y₁).functionField, v₀ (R₁ W) = R₂ (v W))
      (_ : ∀ P, P ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ ↔
        v₀ P ∈ Inertia.openSourceBoundaryPlaces c₂ j₂)
      (_ : ∀ γ : Gal(Ω₁/X₁.functionField),
        uIso (fieldSourceAbsoluteGaloisHom X₁.functionField Ω₁ p₀₁ γ) =
          fieldSourceAbsoluteGaloisHom X₂.functionField Ω₂ p₀₂
            (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ))
      (u : π₁ᵉᵗ(x₁)),
      originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
          (TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, x₁)) (tameProjection c₁ j₁ x₁ u)) =
        TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂))
          (tameProjection c₂ j₂ x₂ (uIso u)) := by
  intro M₁ M₂ originalCoefficient₁ originalCoefficient₂ R₁ R₂ p₀₁ p₀₂
    v₀ hcomap₀ hdeg₀ hrestrict₀ hboundary₀' huIso
  classical
  have : QuasiCompact p₀₁ :=
    { isCompact_preimage := fun V _ _ => (Set.toFinite (p₀₁ ⁻¹' V)).isCompact }
  have hp₀₁ : p₀₁ ≫ (j₁ ≫ c₁) =
      Spec.map (CommRingCat.ofHom (algebraMap k X₁.functionField)) :=
    fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁)
  have hp₀₂ : p₀₂ ≫ (j₂ ≫ c₂) =
      Spec.map (CommRingCat.ofHom (algebraMap k X₂.functionField)) :=
    fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)
  let B₀₁ := CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) p₀₁ hp₀₁
  let B₀₂ := CurveModel.genericFieldSourceRatFuncAlgebra (j₂ ≫ c₂) p₀₂ hp₀₂
  let : Algebra (RatFunc k) X₁.functionField := B₀₁.val
  let : Algebra (RatFunc k) X₂.functionField := B₀₂.val
  have : IsScalarTower k (RatFunc k) X₁.functionField := B₀₁.property.1
  have : IsScalarTower k (RatFunc k) X₂.functionField := B₀₂.property.1
  have : FunctionField k X₁.functionField := B₀₁.property.2.1
  have : FunctionField k X₂.functionField := B₀₂.property.2.1
  have : HasPrincipalDivisors k X₁.functionField :=
    CurveModel.genericFieldSource_hasPrincipalDivisors (j₁ ≫ c₁) p₀₁ hp₀₁
  have : HasPrincipalDivisors k X₂.functionField :=
    CurveModel.genericFieldSource_hasPrincipalDivisors (j₂ ≫ c₂) p₀₂ hp₀₂
  have : IsCurveOver k X₁.functionField := FunctionField.isCurveOver k X₁.functionField
  have : IsCurveOver k X₂.functionField := FunctionField.isCurveOver k X₂.functionField
  have : Algebra.EssFiniteType k X₁.functionField :=
    FunctionField.essFiniteType k X₁.functionField
  have : Algebra.EssFiniteType k X₂.functionField :=
    FunctionField.essFiniteType k X₂.functionField
  let m₀₁ := Inertia.openSourceBoundaryModulus c₁ j₁
  let m₀₂ := Inertia.openSourceBoundaryModulus c₂ j₂
  let e₀₁ := IsSepClosure.equiv X₁.functionField (SeparableClosure X₁.functionField) Ω₁
  let e₀₂ := IsSepClosure.equiv X₂.functionField (SeparableClosure X₂.functionField) Ω₂
  let C₀₁ := rayClassTameAbelianEquivOfClosure c₁ j₁ Ω₁ e₀₁
  let C₀₂ := rayClassTameAbelianEquivOfClosure c₂ j₂ Ω₂ e₀₂
  let Φ₀ := originalAbelianEquivOfMarked sigma π₁ π₂ Φ hΦ
  let ρ₀ := (ContinuousMonoidHom.ofClass C₀₂.symm).comp
    ((ContinuousMonoidHom.ofClass Φ₀).comp
      (ContinuousMonoidHom.ofClass C₀₁))
  have hmod₀ (P : Place k X₁.functionField) : m₀₂ (v₀ P) = m₀₁ P := by
    by_cases hP : P ∈ Inertia.openSourceBoundaryPlaces c₁ j₁
    · have hQ := (hboundary₀' P).mp hP
      rw [Inertia.openSourceBoundaryModulus_apply,
        Inertia.openSourceBoundaryModulus_apply, ite_eq_left hQ, ite_eq_left hP]
    · have hQ : v₀ P ∉ Inertia.openSourceBoundaryPlaces c₂ j₂ :=
        fun h => hP ((hboundary₀' P).mpr h)
      rw [Inertia.openSourceBoundaryModulus_apply,
        Inertia.openSourceBoundaryModulus_apply, ite_eq_right hQ, ite_eq_right hP]
  have hfrob₀ := originalRayFrobenius_of_nativeStages k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ σ ψ v hNative v₀ hdeg₀ hrestrict₀ hmod₀
  obtain ⟨ρψ, hρψ, _⟩ := existsUnique_nativeRayHom_of_finiteConstant_fieldEquiv
    ψ₀ v₀ hcomap₀ m₀₁ m₀₂ (Inertia.openSourceBoundaryModulus_le_one c₁ j₁)
      (Inertia.openSourceBoundaryModulus_le_one c₂ j₂) hmod₀ A hA₀
  have hρeq : ρ₀ = ρψ := nativeRayHom_ext_of_arithmeticFrobenius m₀₁ m₀₂ ρ₀ ρψ
    (fun P hP => (hfrob₀ P hP).trans (hρψ.2 P hP).symm)
  have hC₀₁ (γ : Gal(Ω₁/X₁.functionField)) :
      C₀₁ (QuotientGroup.mk' (artinRaySubgroup m₀₁)
        (localAbsoluteAbelianizationQuotientMap X₁.functionField γ)) =
      TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, x₁))
        (tameProjection c₁ j₁ x₁ (fieldSourceAbsoluteGaloisHom X₁.functionField Ω₁ p₀₁ γ)) := by
    exact nativeRayClass_apply_absolute c₁ j₁ e₀₁ γ
  have hC₀₂ (γ : Gal(Ω₂/X₂.functionField)) :
      C₀₂ (QuotientGroup.mk' (artinRaySubgroup m₀₂)
        (localAbsoluteAbelianizationQuotientMap X₂.functionField γ)) =
      TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂))
        (tameProjection c₂ j₂ x₂ (fieldSourceAbsoluteGaloisHom X₂.functionField Ω₂ p₀₂ γ)) := by
    exact nativeRayClass_apply_absolute c₂ j₂ e₀₂ γ
  have hfullAbelian (u : π₁ᵉᵗ(x₁)) :
      Φ₀ (TopologicalAbelianization.mk (π₁ᵗ(c₁, j₁, x₁)) (tameProjection c₁ j₁ x₁ u)) =
        TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂))
          (tameProjection c₂ j₂ x₂ (uIso u)) := by
    obtain ⟨γ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective X₁.functionField Ω₁ p₀₁ u
    let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ
    let z := localAbsoluteAbelianizationQuotientMap X₁.functionField γ
    have hz : FunctionField.nativeFieldIsoAbelianEquiv ψ₀ A hA₀ z =
        localAbsoluteAbelianizationQuotientMap X₂.functionField γ' := by
      have hgal := DFunLike.congr_fun
        (FunctionField.nativeFieldIsoGaloisEquiv_eq_supplied ψ₀ A hA₀) γ
      have hquotient := FunctionField.nativeFieldIsoAbelianEquiv_mk ψ₀ A hA₀ γ
      exact hquotient.trans
        (congrArg (localAbsoluteAbelianizationQuotientMap X₂.functionField) hgal)
    let rayClass := QuotientGroup.mk' (artinRaySubgroup m₀₁) z
    have hmarked := (C₀₂.apply_symm_apply (Φ₀ (C₀₁ rayClass))).symm
    have hray := congrArg (fun q => C₀₂ q) (DFunLike.congr_fun hρeq rayClass)
    have hrep := congrArg (fun q => C₀₂ q) (hρψ.1 z)
    have htarget := congrArg (fun q => C₀₂ (QuotientGroup.mk' (artinRaySubgroup m₀₂) q)) hz
    have hsourceClass := congrArg (fun q => Φ₀ q) (hC₀₁ γ)
    have htargetClass := hC₀₂ γ'
    have hscheme := congrArg
      (fun q => TopologicalAbelianization.mk (π₁ᵗ(c₂, j₂, x₂)) (tameProjection c₂ j₂ x₂ q))
      (huIso γ)
    exact hsourceClass.symm.trans (hmarked.trans (hray.trans
      (hrep.trans (htarget.trans (htargetClass.trans hscheme.symm)))))
  exact hfullAbelian

private def NativeFirstGeometricKernelComparison
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (ψ₀ : X₁.functionField ≃+* X₂.functionField) (A : Ω₁ ≃+* Ω₂)
    (hA₀ : ∀ z, A (algebraMap X₁.functionField Ω₁ z) =
      algebraMap X₂.functionField Ω₂ (ψ₀ z))
    (uIso : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(x₂)) : Prop :=
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let y₁ := (Y₁).genericExtensionMorphism Ω₁
    let y₂ := (Y₂).genericExtensionMorphism Ω₂
    let δ₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ y₁ x₁ M₁.overOriginal
    let δ₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ y₂ x₂ M₂.overOriginal
    let p₁ := (Y₁).fromSpecStalk (genericPoint Y₁)
    let p₂ := (Y₂).fromSpecStalk (genericPoint Y₂)
    let q₁ := (AbelianProSigmaQuotient.mk Set.univ (π₁).toMonoidHom.ker).comp
      (δ₁.comp (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁))
    let q₂ := (AbelianProSigmaQuotient.mk Set.univ (π₂).toMonoidHom.ker).comp
      (δ₂.comp (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂))
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂
      (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
      (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)
    let r₁ := Limits.pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
    let r₂ := Limits.pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
    let hd₁ := TameGenericMarking.projection_denseRange k κ (j₁ ≫ c₁) M₁
    let hd₂ := TameGenericMarking.projection_denseRange k κ (j₂ ≫ c₂) M₂
    let _ : Algebra X₁.functionField (Y₁).functionField := (r₁.denseFieldMap hd₁).toAlgebra
    let _ : Algebra X₂.functionField (Y₂).functionField := (r₂.denseFieldMap hd₂).toAlgebra
    let p₀₁ := X₁.fromSpecStalk (genericPoint X₁)
    let p₀₂ := X₂.fromSpecStalk (genericPoint X₂)
    ∀ (hA : ∀ z, A (algebraMap (Y₁).functionField Ω₁ z) =
        algebraMap (Y₂).functionField Ω₂ (ψ z))
      (_ : ∀ γ : Gal(Ω₁/(Y₁).functionField),
        Φab (q₁ γ) = q₂ (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ A hA γ))
      (_ : ∀ γ : Gal(Ω₁/X₁.functionField),
        uIso (fieldSourceAbsoluteGaloisHom X₁.functionField Ω₁ p₀₁ γ) =
          fieldSourceAbsoluteGaloisHom X₂.functionField Ω₂ p₀₂
            (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ)),
    let π₀ := arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁
    let F : π₁ᵉᵗ(x₁) →ₜ* ArithmeticFirstQuotient (π₂).toMonoidHom.ker :=
      (ContinuousMonoidHom.ofClass
        (firstEquivOfMarked sigma π₁ π₂ Φ hΦ)).comp
          ((arithmeticFirstMk (π₁).toMonoidHom.ker).comp (tameProjection c₁ j₁ x₁))
    let G : π₁ᵉᵗ(x₁) →ₜ* ArithmeticFirstQuotient (π₂).toMonoidHom.ker :=
      (arithmeticFirstMk (π₂).toMonoidHom.ker).comp
        ((tameProjection c₂ j₂ x₂).comp uIso)
    ∀ u : π₀.toMonoidHom.ker, F u.val = G u.val

omit [Finite k] [IsAlgClosed κ] [IsNormalIntegral C₁] [IsNormalIntegral X₁]
  [IsLocallyNoetherian X₁] [IsNormalIntegral C₂] [IsNormalIntegral X₂]
  [IsLocallyNoetherian X₂] [GeometricallyConnected c₁] [GeometricallyConnected c₂] in
/-- The actual curve map and the given marked map coincide on the geometric
kernel of the arithmetic first quotient. -/
private theorem originalFirst_geometricKernel_eq
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (ψ₀ : X₁.functionField ≃+* X₂.functionField) (A : Ω₁ ≃+* Ω₂)
    (hA₀ : ∀ z, A (algebraMap X₁.functionField Ω₁ z) =
      algebraMap X₂.functionField Ω₂ (ψ₀ z))
    (uIso : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(x₂)) :
    NativeFirstGeometricKernelComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ ψ ψ₀ A hA₀ uIso := by
  have : T2Space Gal(κ/k) := krullTopology_t2
  have : CompactSpace (π₁).toMonoidHom.ker :=
    ContinuousMonoidHom.compactSpace_ker (G := π₁ᵗ(c₁, j₁, x₁)) (H := Gal(κ/k)) π₁
  have : CompactSpace (π₂).toMonoidHom.ker :=
    ContinuousMonoidHom.compactSpace_ker (G := π₁ᵗ(c₂, j₂, x₂)) (H := Gal(κ/k)) π₂
  have firstMk := markedFirstMk_eq_of_geometricAbelianization sigma π₁ π₂ Φ hΦ
  unfold NativeFirstGeometricKernelComparison
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ y₁ y₂ δ₁ δ₂ p₁ p₂ q₁ q₂ Φab
    r₁ r₂ hd₁ hd₂ originalToGeometric₁ originalToGeometric₂ p₀₁ p₀₂ hA hreal huIso π₀ F G
  have : IsScalarTower X₁.functionField (Y₁).functionField Ω₁ :=
    IsScalarTower.of_algebraMap_eq'
      (matchedGeneric_arithmeticFunctionFieldMap_eq r₁ hd₁ Ω₁ M₁.overOriginal).symm
  have : IsScalarTower X₂.functionField (Y₂).functionField Ω₂ :=
    IsScalarTower.of_algebraMap_eq'
      (matchedGeneric_arithmeticFunctionFieldMap_eq r₂ hd₂ Ω₂ M₂.overOriginal).symm
  have hgeomImage (γ : Gal(Ω₁/(Y₁).functionField)) :
      F (pointedFundamentalGroupHom r₁ y₁ x₁ M₁.overOriginal
          (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁ γ)) =
        G (pointedFundamentalGroupHom r₁ y₁ x₁ M₁.overOriginal
          (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁ γ)) := by
    let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ A hA γ
    have hn₁ : pointedFundamentalGroupHom r₁ y₁ x₁ M₁.overOriginal
          (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁ γ) =
        fieldSourceAbsoluteGaloisHom X₁.functionField Ω₁ p₀₁
          (γ.restrictScalars X₁.functionField) := by
      have natural := Inertia.pointedFundamentalGroupHom_fieldSource_eq_absoluteGenericGalois
        (Y₁).functionField Ω₁ r₁ p₁ M₁.overOriginal γ
      have source := DFunLike.congr_fun
        (Inertia.absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom X₁ Ω₁)
        (γ.restrictScalars X₁.functionField)
      exact natural.trans source
    have hn₂ : pointedFundamentalGroupHom r₂ y₂ x₂ M₂.overOriginal
          (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂ γ') =
        fieldSourceAbsoluteGaloisHom X₂.functionField Ω₂ p₀₂
          (γ'.restrictScalars X₂.functionField) := by
      have natural := Inertia.pointedFundamentalGroupHom_fieldSource_eq_absoluteGenericGalois
        (Y₂).functionField Ω₂ r₂ p₂ M₂.overOriginal γ'
      have source := DFunLike.congr_fun
        (Inertia.absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom X₂ Ω₂)
        (γ'.restrictScalars X₂.functionField)
      exact natural.trans source
    have hr : GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀
          (γ.restrictScalars X₁.functionField) = γ'.restrictScalars X₂.functionField := by
      ext z
      rfl
    have huIsoγ : uIso (pointedFundamentalGroupHom r₁ y₁ x₁ M₁.overOriginal
          (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁ γ)) =
        pointedFundamentalGroupHom r₂ y₂ x₂ M₂.overOriginal
          (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂ γ') := by
      rw [hn₁, huIso, hr, hn₂]
    let a := pointedFundamentalGroupHom r₁ y₁ x₁ M₁.overOriginal
      (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁ γ)
    let b := pointedFundamentalGroupHom r₂ y₂ x₂ M₂.overOriginal
      (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂ γ')
    let d₁ := δ₁ (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁ γ)
    let d₂ := δ₂ (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂ γ')
    have h₁ : d₁.val = tameProjection c₁ j₁ x₁ a :=
      pointedGeometricTameArithmeticProjection_apply k κ c₁ j₁ y₁ x₁ M₁.overOriginal _
    have h₂ : d₂.val = tameProjection c₂ j₂ x₂ b :=
      pointedGeometricTameArithmeticProjection_apply k κ c₂ j₂ y₂ x₂ M₂.overOriginal _
    have actualAbelian : Φab (AbelianProSigmaQuotient.mk Set.univ (π₁).toMonoidHom.ker d₁) =
        AbelianProSigmaQuotient.mk Set.univ (π₂).toMonoidHom.ker d₂ := hreal γ
    have hfirst := firstMk d₁ d₂ actualAbelian
    calc
      F a = firstEquivOfMarked sigma π₁ π₂ Φ hΦ
          (arithmeticFirstMk (π₁).toMonoidHom.ker d₁.val) :=
        congrArg (fun t => firstEquivOfMarked sigma π₁ π₂ Φ hΦ
          (arithmeticFirstMk (π₁).toMonoidHom.ker t)) h₁.symm
      _ = arithmeticFirstMk (π₂).toMonoidHom.ker d₂.val := hfirst
      _ = arithmeticFirstMk (π₂).toMonoidHom.ker (tameProjection c₂ j₂ x₂ b) :=
        congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) h₂
      _ = G a := congrArg
        (fun t => arithmeticFirstMk (π₂).toMonoidHom.ker (tameProjection c₂ j₂ x₂ t))
        huIsoγ.symm
  have : IsNormalIntegral (Y₁) := Smooth.isNormalIntegral_of_isIntegral
    (Limits.pullback.fst (Spec.algebraMap k κ) (j₁ ≫ c₁))
  have : QuasiCompact p₁ :=
    { isCompact_preimage := fun V _ _ => (Set.toFinite (p₁ ⁻¹' V)).isCompact }
  have hgeom : ∀ u : π₀.toMonoidHom.ker, F u.val = G u.val :=
    eq_on_kernel_of_eq_on_range π₀.toMonoidHom
      (pointedFundamentalGroupHom r₁ y₁ x₁ M₁.overOriginal).toMonoidHom F G
      (commonArithmeticPoint_projection_exact k κ X₁ (j₁ ≫ c₁) y₁ x₁ M₁.overOriginal).2
      (fun η => by
        obtain ⟨γ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective
          (Y₁).functionField Ω₁ p₁ η
        exact hgeomImage γ)
  exact hgeom

private def NativeOriginalFirstRealization
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (σ : κ ≃+* κ) : Prop :=
  ∃ (σ₀ : k ≃+* k) (f₀ : X₁ ≅ X₂),
    (∀ a : k, σ (algebraMap k κ a) = algebraMap k κ (σ₀ a)) ∧
    (f₀.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom σ₀.toRingHom) =
      j₁ ≫ c₁) ∧
    ∃ (s₀ : fiber (x₁ ≫ f₀.hom) ≅ fiber x₂)
      (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
      ∀ u : π₁ᵉᵗ(x₁),
        arithmeticFirstMk (π₂).toMonoidHom.ker
            (tameProjection c₂ j₂ x₂
              (continuousConjAut s₀ (fundamentalGroupHom f₀.hom x₁ u))) =
          b.val⁻¹ * firstEquivOfMarked sigma π₁ π₂ Φ hΦ
            (arithmeticFirstMk (π₁).toMonoidHom.ker (tameProjection c₁ j₁ x₁ u)) *
            b.val

private def NativeOriginalFirstDescent
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (A : Ω₁ ≃+* Ω₂) : Prop :=
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let y₁ := (Y₁).genericExtensionMorphism Ω₁
    let y₂ := (Y₂).genericExtensionMorphism Ω₂
    let δ₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ y₁ x₁ M₁.overOriginal
    let δ₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ y₂ x₂ M₂.overOriginal
    let p₁ := (Y₁).fromSpecStalk (genericPoint Y₁)
    let p₂ := (Y₂).fromSpecStalk (genericPoint Y₂)
    let q₁ := (AbelianProSigmaQuotient.mk Set.univ (π₁).toMonoidHom.ker).comp
      (δ₁.comp (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁))
    let q₂ := (AbelianProSigmaQuotient.mk Set.univ (π₂).toMonoidHom.ker).comp
      (δ₂.comp (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂))
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂
      (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
      (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (_ : ∀ z : κ, ψ (algebraMap κ (Y₁).functionField z) =
        algebraMap κ (Y₂).functionField (σ z))
      (_ : ∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
        ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
          coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z))
      (_ : ∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom)
      (_ : ∀ t, v (originalGeometricBoundaryEquiv k κ c₁ j₁ t).val =
        (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ t)).val)
      (hA : ∀ z, A (algebraMap (Y₁).functionField Ω₁ z) =
        algebraMap (Y₂).functionField Ω₂ (ψ z))
      (_ : ∀ γ : Gal(Ω₁/(Y₁).functionField),
        Φab (q₁ γ) = q₂ (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ A hA γ)),
      NativeOriginalFirstRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ

omit [IsNormalIntegral C₁] [IsNormalIntegral X₁] [IsLocallyNoetherian X₁]
    [CompactSpace X₁] [QuasiSeparatedSpace X₁] [GeometricallyConnected c₁]
    [IsNormalIntegral C₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
    [CompactSpace X₂] [QuasiSeparatedSpace X₂] [GeometricallyConnected c₂] in
/-- Descent to the original open curves preserves the generic points, degrees and boundary. -/
private theorem descend_pointed_open_models
    (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (A : Ω₁ ≃+* Ω₂) :
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let R₁ := TameGenericMarking.originalGeometricPlaceRestrict k κ c₁ j₁ M₁
    let R₂ := TameGenericMarking.originalGeometricPlaceRestrict k κ c₂ j₂ M₂
    let _ : Algebra κ Ω₁ := M₁.geometricAlgebra
    let _ : Algebra κ Ω₂ := M₂.geometricAlgebra
    ∀ (_ : ∀ z : κ, ψ (algebraMap κ (Y₁).functionField z) =
        algebraMap κ (Y₂).functionField (σ z))
      (_ : ∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
        ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
          coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z))
      (_ : ∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom)
      (_ : ∀ t, v (originalGeometricBoundaryEquiv k κ c₁ j₁ t).val =
        (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ t)).val)
      (_ : ∀ z, A (algebraMap (Y₁).functionField Ω₁ z) =
        algebraMap (Y₂).functionField Ω₂ (ψ z)),
    ∃ (σ₀ : k ≃+* k) (ψ₀ : X₁.functionField ≃+* X₂.functionField)
      (v₀ : Place k X₁.functionField ≃ Place k X₂.functionField) (f₀ : X₁ ≅ X₂),
      (∀ z, σ (algebraMap k κ z) = algebraMap k κ (σ₀ z)) ∧
      (f₀.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom σ₀.toRingHom) = j₁ ≫ c₁) ∧
      (∀ z, A (algebraMap X₁.functionField Ω₁ z) = algebraMap X₂.functionField Ω₂ (ψ₀ z)) ∧
      (∀ z, A (algebraMap κ Ω₁ z) = algebraMap κ Ω₂ (σ z)) ∧
      (Spec.map (CommRingCat.ofHom A.symm.toRingHom) ≫ x₂ = x₁ ≫ f₀.hom) ∧
      (∀ P, (v₀ P).toValuationSubring = P.toValuationSubring.comap ψ₀.symm.toRingHom) ∧
      (∀ P, (v₀ P).deg = P.deg) ∧
      (∀ W, v₀ (R₁ W) = R₂ (v W)) ∧
      (∀ P, P ∈ Inertia.openSourceBoundaryPlaces c₁ j₁ ↔
        v₀ P ∈ Inertia.openSourceBoundaryPlaces c₂ j₂) := by
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂
    originalCoefficient₁ originalCoefficient₂ R₁ R₂ geom₁ geom₂ hcoeff hcommute hcomap hcusp hA
  classical
  let C₁' := originalGeometricOpenPairModel k κ c₁ j₁
  let C₂' := originalGeometricOpenPairModel k κ c₂ j₂
  let jbar₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
  let jbar₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
  let r₁ := Limits.pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
  let r₂ := Limits.pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
  let hd₁ := TameGenericMarking.projection_denseRange k κ (j₁ ≫ c₁) M₁
  let hd₂ := TameGenericMarking.projection_denseRange k κ (j₂ ≫ c₂) M₂
  let i₁ := r₁.denseFieldMap hd₁
  let i₂ := r₂.denseFieldMap hd₂
  let : Algebra X₁.functionField (Y₁).functionField := i₁.toAlgebra
  let : Algebra X₂.functionField (Y₂).functionField := i₂.toAlgebra
  have hi₁ (z : X₁.functionField) :
      algebraMap X₁.functionField Ω₁ z = algebraMap (Y₁).functionField Ω₁ (i₁ z) :=
    (DFunLike.congr_fun
      (matchedGeneric_arithmeticFunctionFieldMap_eq r₁ hd₁ Ω₁ M₁.overOriginal) z).symm
  have hi₂ (z : X₂.functionField) :
      algebraMap X₂.functionField Ω₂ z = algebraMap (Y₂).functionField Ω₂ (i₂ z) :=
    (DFunLike.congr_fun
      (matchedGeneric_arithmeticFunctionFieldMap_eq r₂ hd₂ Ω₂ M₂.overOriginal) z).symm
  obtain ⟨ψ₀, hψ₀, _⟩ := existsUnique_original_fieldEquiv_of_coefficientAction
    k κ c₁ c₂ j₁ j₂ ψ hcommute
  obtain ⟨σ₀, hσ₀, _⟩ := FieldTheory.exists_unique_finiteConstantRingEquiv
    (k₁ := k) (k₂ := k) rfl σ
  let qX₁ := jbar₁ ≫ C₁'.toBase
  let qX₂ := jbar₂ ≫ C₂'.toBase
  have hsq₁ : IsPullback r₁ qX₁ (j₁ ≫ c₁) (Spec.algebraMap k κ) := by
    rw [show qX₁ = Limits.pullback.fst (Spec.algebraMap k κ) (j₁ ≫ c₁) from
      originalGeometricOpen_structure k κ c₁ j₁]
    exact (IsPullback.of_hasPullback (Spec.algebraMap k κ) (j₁ ≫ c₁)).flip
  have hsq₂ : IsPullback r₂ qX₂ (j₂ ≫ c₂) (Spec.algebraMap k κ) := by
    rw [show qX₂ = Limits.pullback.fst (Spec.algebraMap k κ) (j₂ ≫ c₂) from
      originalGeometricOpen_structure k κ c₂ j₂]
    exact (IsPullback.of_hasPullback (Spec.algebraMap k κ) (j₂ ≫ c₂)).flip
  have hic₁ (z : k) : i₁ (algebraMap k X₁.functionField z) =
      algebraMap κ (Y₁).functionField (algebraMap k κ z) :=
    functionFieldMap_constantPullback_commutes (j₁ ≫ c₁) r₁ qX₁ hsq₁ hd₁ z
  have hic₂ (z : k) : i₂ (algebraMap k X₂.functionField z) =
      algebraMap κ (Y₂).functionField (algebraMap k κ z) :=
    functionFieldMap_constantPullback_commutes (j₂ ≫ c₂) r₂ qX₂ hsq₂ hd₂ z
  have hcoeff₀ (z : k) : ψ₀ (algebraMap k X₁.functionField z) =
      algebraMap k X₂.functionField (σ₀ z) := by
    apply i₂.injective
    rw [hψ₀, hic₁, hcoeff, hσ₀, hic₂]
  have hA₀ (z : X₁.functionField) : A (algebraMap X₁.functionField Ω₁ z) =
      algebraMap X₂.functionField Ω₂ (ψ₀ z) := by
    rw [hi₁, hA, ← hψ₀, ← hi₂]
  let y₁ := (Y₁).genericExtensionMorphism Ω₁
  let y₂ := (Y₂).genericExtensionMorphism Ω₂
  have hYcoeff₁ : y₁ ≫ qX₁ = ξ κ Ω₁ := by
    rw [show qX₁ = Limits.pullback.fst (Spec.algebraMap k κ) (j₁ ≫ c₁) from
      originalGeometricOpen_structure k κ c₁ j₁]
    exact M₁.overCoefficient
  have hYcoeff₂ : y₂ ≫ qX₂ = ξ κ Ω₂ := by
    rw [show qX₂ = Limits.pullback.fst (Spec.algebraMap k κ) (j₂ ≫ c₂) from
      originalGeometricOpen_structure k κ c₂ j₂]
    exact M₂.overCoefficient
  have : IsScalarTower κ (Y₁).functionField Ω₁ :=
    genericExtensionMorphism_scalarTower_of_coefficient qX₁ hYcoeff₁
  have : IsScalarTower κ (Y₂).functionField Ω₂ :=
    genericExtensionMorphism_scalarTower_of_coefficient qX₂ hYcoeff₂
  have hAκ (z : κ) : A (algebraMap κ Ω₁ z) = algebraMap κ Ω₂ (σ z) := by
    rw [IsScalarTower.algebraMap_apply κ (Y₁).functionField Ω₁, hA, hcoeff,
      ← IsScalarTower.algebraMap_apply κ (Y₂).functionField Ω₂]
  obtain ⟨v₀, hcomap₀, hord₀, hdeg₀⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv σ₀ ψ₀ hcoeff₀
  have hinverse₀ (z : X₂.functionField) : i₁ (ψ₀.symm z) = ψ.symm (i₂ z) := by
    apply ψ.injective
    rw [ψ.apply_symm_apply, ← hψ₀, ψ₀.apply_symm_apply]
  have hrestrict₀ (W : Place κ (Y₁).functionField) : v₀ (R₁ W) = R₂ (v W) := by
    apply Place.ext
    rw [hcomap₀, TameGenericMarking.originalGeometricPlaceRestrict_toValuationSubring,
      TameGenericMarking.originalGeometricPlaceRestrict_toValuationSubring, hcomap]
    ext z
    change i₁ (ψ₀.symm z) ∈ W.toValuationSubring ↔ ψ.symm (i₂ z) ∈ W.toValuationSubring
    rw [hinverse₀]
  have hboundary (W : Place κ (Y₁).functionField) :
      W ∈ C₁'.openBoundaryPlaces jbar₁ ↔ v W ∈ C₂'.openBoundaryPlaces jbar₂ := by
    constructor
    · intro hW
      obtain ⟨s, hs⟩ := (originalGeometricBoundaryEquiv k κ c₁ j₁).surjective ⟨W, hW⟩
      have hv : v W = (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).val :=
        (congrArg v (congrArg Subtype.val hs)).symm.trans (hcusp s)
      rw [hv]
      exact (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).property
    · intro hW
      obtain ⟨s, hs⟩ := (originalGeometricBoundaryEquiv k κ c₂ j₂).surjective ⟨v W, hW⟩
      have hv : v (originalGeometricBoundaryEquiv k κ c₁ j₁ (τ.symm s)).val = v W :=
        (hcusp (τ.symm s)).trans
          ((congrArg (fun t => (originalGeometricBoundaryEquiv k κ c₂ j₂ t).val)
            (τ.apply_symm_apply s)).trans (congrArg Subtype.val hs))
      exact v.injective hv ▸ (originalGeometricBoundaryEquiv k κ c₁ j₁ (τ.symm s)).property
  let N₁ := literalOpenPairModel c₁ j₁
  let N₂ := literalOpenPairModel c₂ j₂
  have hboundary₀ (P : Place k X₁.functionField) :
      P ∈ N₁.openBoundaryPlaces j₁ ↔ v₀ P ∈ N₂.openBoundaryPlaces j₂ := by
    obtain ⟨W, hW⟩ :=
      TameGenericMarking.originalGeometricPlaceRestrict_surjective k κ c₁ j₁ M₁ P
    rw [literalOpenPairModel_openBoundaryPlaces, literalOpenPairModel_openBoundaryPlaces]
    rw [← hW, hrestrict₀]
    rw [TameGenericMarking.originalGeometricPlaceRestrict_boundary_iff,
      TameGenericMarking.originalGeometricPlaceRestrict_boundary_iff]
    exact hboundary W
  obtain ⟨t₀, ht₀, hfield₀⟩ :=
    CurveModel.exists_semilinear_iso_functionFieldMap_eq σ₀ ψ₀ hcoeff₀ N₁ N₂
  have hmodelPoint₀ := CurveModel.iso_apply_closedPoint_of_functionFieldMap
    ψ₀ v₀ hord₀ N₁ N₂ t₀ hfield₀
  obtain ⟨f₀, hf₀⟩ := @AnabelianGeometry.FunctionField.exists_openIso_of_modelIso_place_map
    k k _ _ X₁.functionField X₂.functionField _ _ _ _ N₁ N₂ v₀ t₀ hmodelPoint₀ X₁ X₂
    inferInstance inferInstance j₁ j₂ (inferInstanceAs (IsOpenImmersion j₁))
    (inferInstanceAs (IsOpenImmersion j₂)) hboundary₀
  have hbase₀ : f₀.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom σ₀.toRingHom) =
      j₁ ≫ c₁ := by
    let scalar := Spec.map (CommRingCat.ofHom σ₀.toRingHom)
    have hopen : f₀.hom ≫ j₂ = j₁ ≫ t₀.hom := hf₀
    have hproper : t₀.hom ≫ c₂ ≫ scalar = c₁ := ht₀
    change f₀.hom ≫ (j₂ ≫ c₂) ≫ scalar = j₁ ≫ c₁
    calc
      _ = (f₀.hom ≫ j₂) ≫ (c₂ ≫ scalar) := by
        simp only [Category.assoc]
      _ = (j₁ ≫ t₀.hom) ≫ (c₂ ≫ scalar) :=
        congrArg (fun a : X₁ ⟶ C₂ => a ≫ (c₂ ≫ scalar)) hopen
      _ = j₁ ≫ c₁ := (Category.assoc _ _ _).trans (congrArg (fun a => j₁ ≫ a) hproper)
  let p₀₁ := X₁.fromSpecStalk (genericPoint X₁)
  let p₀₂ := X₂.fromSpecStalk (genericPoint X₂)
  have hsource₀ : p₀₁ ≫ f₀.hom = Spec.map (CommRingCat.ofHom ψ₀.symm.toRingHom) ≫ p₀₂ :=
    literalOpenPairModel_openIso_genericSource c₁ c₂ j₁ j₂ ψ₀ t₀ f₀ hf₀ hfield₀
  have hspec₀ : Spec.map (CommRingCat.ofHom A.symm.toRingHom) ≫ ξ X₂.functionField Ω₂ =
      ξ X₁.functionField Ω₁ ≫ Spec.map (CommRingCat.ofHom ψ₀.symm.toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r : X₂.functionField →+* Ω₁ => Spec.map (CommRingCat.ofHom r))
      (RingHom.ext (GaloisCohomology.suppliedFieldIso_symm_algebraMap ψ₀ A hA₀))
  have hpoint₀ : Spec.map (CommRingCat.ofHom A.symm.toRingHom) ≫ x₂ = x₁ ≫ f₀.hom := by
    change Spec.map (CommRingCat.ofHom A.symm.toRingHom) ≫
      (ξ X₂.functionField Ω₂ ≫ p₀₂) = (ξ X₁.functionField Ω₁ ≫ p₀₁) ≫ f₀.hom
    rw [← Category.assoc, hspec₀, Category.assoc, ← hsource₀, ← Category.assoc]
  refine ⟨σ₀, ψ₀, v₀, f₀, hσ₀, hbase₀, hA₀, hAκ, hpoint₀, hcomap₀, hdeg₀, hrestrict₀, ?_⟩
  intro P
  rw [← literalOpenPairModel_openBoundaryPlaces c₁ j₁,
    ← literalOpenPairModel_openBoundaryPlaces c₂ j₂]
  exact hboundary₀ P

/-- Descend the paired geometric maps and compare the induced arithmetic
first-quotient map with the original marked first map. -/
private theorem nativeOriginalFirstRealization_of_geometric
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (A : Ω₁ ≃+* Ω₂)
    (hNative : ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E) :
    NativeOriginalFirstDescent k κ c₁ c₂ j₁ j₂ sigma Φ hΦ τ v σ ψ A := by
  unfold NativeOriginalFirstDescent
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ y₁ y₂ δ₁ δ₂ p₁ p₂ q₁ q₂
    Φab originalCoefficient₁ originalCoefficient₂ hcoeff hcommute hcomap hcusp hA hreal
  classical
  let : Algebra k Ω₁ := M₁.baseAlgebra
  let : Algebra k Ω₂ := M₂.baseAlgebra
  let : Algebra κ Ω₁ := M₁.geometricAlgebra
  let : Algebra κ Ω₂ := M₂.geometricAlgebra
  have : IsScalarTower k κ Ω₁ := M₁.coefficientTower
  have : IsScalarTower k κ Ω₂ := M₂.coefficientTower
  have : IsScalarTower k X₁.functionField Ω₁ :=
    genericExtensionMorphism_scalarTower_of_coefficient (j₁ ≫ c₁) M₁.overBase
  have : IsScalarTower k X₂.functionField Ω₂ :=
    genericExtensionMorphism_scalarTower_of_coefficient (j₂ ≫ c₂) M₂.overBase
  obtain ⟨σ₀, ψ₀, v₀, f₀, hσ₀, hbase₀, hA₀, hAκ, hpoint₀,
    hcomap₀, hdeg₀, hrestrict₀, hboundary₀'⟩ :=
    descend_pointed_open_models k κ c₁ c₂ j₁ j₂ τ v σ ψ A hcoeff hcommute hcomap hcusp hA
  let p₀₁ := X₁.fromSpecStalk (genericPoint X₁)
  let p₀₂ := X₂.fromSpecStalk (genericPoint X₂)
  let e₀ := Scheme.Spec.mapIso A.symm.toCommRingCatIso.op
  let s₀ := eqToIso (congrArg fiber hpoint₀.symm) ≪≫ (fiberSourceIso x₂ e₀).symm
  let uIso : π₁ᵉᵗ(x₁) →ₜ* π₁ᵉᵗ(x₂) :=
    (ContinuousMonoidHom.ofClass (continuousConjAut s₀)).comp
      (fundamentalGroupHom f₀.hom x₁)
  have : QuasiCompact p₀₁ :=
    { isCompact_preimage := fun V _ _ => (Set.toFinite (p₀₁ ⁻¹' V)).isCompact }
  have huIso (γ : Gal(Ω₁/X₁.functionField)) :
      uIso (fieldSourceAbsoluteGaloisHom X₁.functionField Ω₁ p₀₁ γ) =
        fieldSourceAbsoluteGaloisHom X₂.functionField Ω₂ p₀₂
          (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ) := by
    let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ
    have hintertwine (z : Ω₂) : A.symm (γ' z) = γ (A.symm z) := by
      change A.symm (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ z) = _
      rw [GaloisCohomology.suppliedFieldIsoGaloisEquiv_apply, A.symm_apply_apply]
    exact geometricIso_fiber_conj_of_ambient f₀ Ω₁ Ω₂ A.symm hpoint₀ γ γ' hintertwine
  have hrestriction (γ : Gal(Ω₁/X₁.functionField)) :
      ((GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀
        γ).restrictScalars k).restrictNormal κ =
        (γ.restrictScalars k).restrictNormal κ := by
    let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ
    change (γ'.restrictScalars k).restrictNormal κ = (γ.restrictScalars k).restrictNormal κ
    apply AlgEquiv.ext
    intro z
    obtain ⟨a, rfl⟩ := σ.surjective z
    apply (algebraMap κ Ω₂).injective
    calc
      algebraMap κ Ω₂ ((γ'.restrictScalars k).restrictNormal κ (σ a)) =
          γ' (algebraMap κ Ω₂ (σ a)) :=
        (γ'.restrictScalars k).restrictNormal_commutes κ (σ a)
      _ = γ' (A (algebraMap κ Ω₁ a)) := congrArg γ' (hAκ a).symm
      _ = A (γ (algebraMap κ Ω₁ a)) := by
        change GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ
          (A (algebraMap κ Ω₁ a)) = _
        rw [GaloisCohomology.suppliedFieldIsoGaloisEquiv_apply, A.symm_apply_apply]
      _ = A (algebraMap κ Ω₁ ((γ.restrictScalars k).restrictNormal κ a)) :=
        congrArg A ((γ.restrictScalars k).restrictNormal_commutes κ a).symm
      _ = algebraMap κ Ω₂ (σ ((γ.restrictScalars k).restrictNormal κ a)) := hAκ _
      _ = algebraMap κ Ω₂ ((γ.restrictScalars k).restrictNormal κ (σ a)) :=
        congrArg (algebraMap κ Ω₂)
          (GaloisCohomology.ringEquiv_commutes_galois_of_finite_base k κ σ
            ((γ.restrictScalars k).restrictNormal κ) a)
  have harith (u : π₁ᵉᵗ(x₁)) :
      arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂ (uIso u) =
        arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁ u := by
    obtain ⟨γ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective X₁.functionField Ω₁ p₀₁ u
    let γ' := GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ₀ A hA₀ γ
    have source := fieldSource_arithmetic_restriction_label_of_alignedComparison
      k X₁.functionField κ Ω₁ (j₁ ≫ c₁) p₀₁ M₁.overBase M₁.aligned γ
    have target := fieldSource_arithmetic_restriction_label_of_alignedComparison
      k X₂.functionField κ Ω₂ (j₂ ≫ c₂) p₀₂ M₂.overBase M₂.aligned γ'
    have mapped := congrArg (fun t => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂ t) (huIso γ)
    exact mapped.trans (target.trans ((hrestriction γ).trans source.symm))
  let π₀ := arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁
  let π' := arithmeticFirstProjection π₂
  let F : π₁ᵉᵗ(x₁) →ₜ* ArithmeticFirstQuotient (π₂).toMonoidHom.ker :=
    (ContinuousMonoidHom.ofClass
      (firstEquivOfMarked sigma π₁ π₂ Φ hΦ)).comp
        ((arithmeticFirstMk (π₁).toMonoidHom.ker).comp (tameProjection c₁ j₁ x₁))
  let G : π₁ᵉᵗ(x₁) →ₜ* ArithmeticFirstQuotient (π₂).toMonoidHom.ker :=
    (arithmeticFirstMk (π₂).toMonoidHom.ker).comp
      ((tameProjection c₂ j₂ x₂).comp uIso)
  have hF (u : π₁ᵉᵗ(x₁)) : π' (F u) = π₀ u :=
    (firstEquivOfMarked_over_base sigma π₁ π₂ Φ hΦ
      (arithmeticFirstMk (π₁).toMonoidHom.ker (tameProjection c₁ j₁ x₁ u))).trans
        ((arithmeticFirstProjection_apply_mk π₁ (tameProjection c₁ j₁ x₁ u)).trans
          (tameArithmeticProjection_apply_projection k κ c₁ j₁ x₁ u))
  have hG (u : π₁ᵉᵗ(x₁)) : π' (G u) = π₀ u :=
    (arithmeticFirstProjection_apply_mk π₂ (tameProjection c₂ j₂ x₂ (uIso u))).trans
      ((tameArithmeticProjection_apply_projection k κ c₂ j₂ x₂ (uIso u)).trans (harith u))
  have hfullAbelian := originalAbelianization_realization_of_nativeRays k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ σ ψ v hNative ψ₀ A hA₀ uIso v₀ hcomap₀ hdeg₀ hrestrict₀ hboundary₀' huIso
  have hgeom := originalFirst_geometricKernel_eq k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ ψ ψ₀ A hA₀ uIso hA hreal huIso
  have : T2Space Gal(κ/k) := krullTopology_t2
  have : T1Space Gal(κ/k) := T2Space.t1Space
  have : CompactSpace (π₁).toMonoidHom.ker :=
    ContinuousMonoidHom.compactSpace_ker (G := π₁ᵗ(c₁, j₁, x₁)) (H := Gal(κ/k)) π₁
  have : CompactSpace (π₂).toMonoidHom.ker :=
    ContinuousMonoidHom.compactSpace_ker (G := π₁ᵗ(c₂, j₂, x₂)) (H := Gal(κ/k)) π₂
  have hglobal (u : π₁ᵉᵗ(x₁)) :
      TopologicalAbelianization.mk (ArithmeticFirstQuotient (π₂).toMonoidHom.ker) (F u) =
        TopologicalAbelianization.mk (ArithmeticFirstQuotient (π₂).toMonoidHom.ker) (G u) :=
    markedFirstAbelianization_eq_of_originalAbelianization sigma π₁ π₂ Φ hΦ
      (tameProjection c₁ j₁ x₁ u) (tameProjection c₂ j₂ x₂ (uIso u)) (hfullAbelian u)
  have : IsMulCommutative π'.toMonoidHom.ker :=
    arithmeticFirstProjection_ker_isMulCommutative π₂
  let : Fintype k := Fintype.ofFinite k
  let γ₀ : Gal(κ/k) := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  obtain ⟨d, hd⟩ := arithmeticFundamentalGroupHom_surjective k κ (j₁ ≫ c₁) x₁ γ₀
  obtain ⟨s, hs, _⟩ := exists_finiteField_section_through_frobenius k κ π₀ d hd
  have hγ₀ : ProCGroups.Generation.TopologicallyGenerates ({γ₀} : Set Gal(κ/k)) :=
    finiteField_frobenius_topologicallyGenerates k κ
  obtain ⟨b, hb⟩ := markedHoms_inner_of_geometric_eq_and_generatorAbelianization
    π₀ π' s hs γ₀ hγ₀ F G hF hG hgeom (hglobal (s γ₀))
  exact ⟨σ₀, f₀, hσ₀, hbase₀, s₀, b, hb⟩

/-- A geometric field equivalence commuting with the original coefficient action
and realizing the marked ray maps descends to the original arithmetic first map
up to a single geometric inner conjugation. No boundary count is needed. -/
theorem finiteField_tameMixed_firstRealization_of_nativeRays
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a)
    (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (hNative : ∀ (E : IntermediateField k κ) [FiniteDimensional k E],
      NativeConstantCoverRayRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ σ ψ v E)
    (hcoeff : ∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
      algebraMap κ (Y₂).functionField (σ a))
    (hcommute : ∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
      ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
        coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z))
    (hcomap : ∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    (∀ t, v (originalGeometricBoundaryEquiv k κ c₁ j₁ t).val =
      (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ t)).val) →
    ∃ (σ₀ : k ≃+* k) (f₀ : X₁ ≅ X₂),
      (∀ a : k, σ (algebraMap k κ a) = algebraMap k κ (σ₀ a)) ∧
      (f₀.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom σ₀.toRingHom) =
        j₁ ≫ c₁) ∧
      ∃ (s₀ : fiber (x₁ ≫ f₀.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
        ∀ u : π₁ᵉᵗ(x₁),
          arithmeticFirstMk (π₂).toMonoidHom.ker
              (tameProjection c₂ j₂ x₂
                (continuousConjAut s₀ (fundamentalGroupHom f₀.hom x₁ u))) =
            b.val⁻¹ * firstEquivOfMarked sigma π₁ π₂ Φ hΦ
              (arithmeticFirstMk (π₁).toMonoidHom.ker (tameProjection c₁ j₁ x₁ u)) *
              b.val := by
  intro originalCoefficient₁ originalCoefficient₂ hcusp
  classical
  let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
  let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
  let : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
  let : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
  have : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
  have : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
  let A := GaloisCohomology.suppliedFieldIsoClosureEquiv ψ Ω₁ Ω₂
  have hA (z : (Y₁).functionField) : A (algebraMap (Y₁).functionField Ω₁ z) =
      algebraMap (Y₂).functionField Ω₂ (ψ z) :=
    GaloisCohomology.suppliedFieldIsoClosureEquiv_algebraMap ψ Ω₁ Ω₂ z
  have hreal := markedGeometricAbelian_realization_of_nativeRays k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ σ ψ v hNative A hA
  exact nativeOriginalFirstRealization_of_geometric k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ τ v σ ψ A hNative hcoeff hcommute hcomap hcusp hA hreal

/-- Realization on the geometric abelian quotient and on the arithmetic
first quotient, with the same separable-closure map on both curves. -/
@[expose] def NativeFiniteFieldMarkedRealization
    (sigma : Set ℕ)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) : Prop :=
    let M₁ := (tameCuspMarking k κ c₁ j₁).toTameGenericMarking
    let M₂ := (tameCuspMarking k κ c₂ j₂).toTameGenericMarking
    let _ : Algebra (Y₁).functionField Ω₁ := M₁.fieldAlgebra
    let _ : Algebra (Y₂).functionField Ω₂ := M₂.fieldAlgebra
    have _ : IsSepClosure (Y₁).functionField Ω₁ := M₁.geometricClosure
    have _ : IsSepClosure (Y₂).functionField Ω₂ := M₂.geometricClosure
    let y₁ := (Y₁).genericExtensionMorphism Ω₁
    let y₂ := (Y₂).genericExtensionMorphism Ω₂
    let δ₁ := pointedGeometricTameArithmeticProjection k κ c₁ j₁ y₁ x₁ M₁.overOriginal
    let δ₂ := pointedGeometricTameArithmeticProjection k κ c₂ j₂ y₂ x₂ M₂.overOriginal
    let p₁ := (Y₁).fromSpecStalk (genericPoint Y₁)
    let p₂ := (Y₂).fromSpecStalk (genericPoint Y₂)
    let q₁ := (AbelianProSigmaQuotient.mk Set.univ (π₁).toMonoidHom.ker).comp
      (δ₁.comp (fieldSourceAbsoluteGaloisHom (Y₁).functionField Ω₁ p₁))
    let q₂ := (AbelianProSigmaQuotient.mk Set.univ (π₂).toMonoidHom.ker).comp
      (δ₂.comp (fieldSourceAbsoluteGaloisHom (Y₂).functionField Ω₂ p₂))
    let Φab := TwoPrimeSet.abelianGeometricEquivOfMarked sigma Set.univ π₁ π₂
      (TwoPrimeSet.outerUnivEquivOfMixed sigma π₁ π₂ Φ)
      (TwoPrimeSet.outerUnivEquivOfMixed_over_base sigma π₁ π₂ Φ hΦ)
    let C₁' := originalGeometricOpenPairModel k κ c₁ j₁
    let C₂' := originalGeometricOpenPairModel k κ c₂ j₂
    let jbar₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
    let jbar₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
    ∃ (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
      (t : C₁'.C ≅ C₂'.C) (f : (Y₁) ≅ (Y₂)),
      (∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
        algebraMap κ (Y₂).functionField (σ a)) ∧
      (∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
        ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
          coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z)) ∧
      (t.hom ≫ C₂'.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = C₁'.toBase) ∧
      (∀ (hdense : DenseRange t.hom) z,
        t.hom.denseFieldMap hdense (C₂'.ffEquiv z) = C₁'.ffEquiv (ψ.symm z)) ∧
      (f.hom ≫ jbar₂ = jbar₁ ≫ t.hom) ∧
      (f.hom ≫ (jbar₂ ≫ C₂'.toBase) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
        jbar₁ ≫ C₁'.toBase) ∧
      ∃ (A : Ω₁ ≃+* Ω₂)
        (hA : ∀ z, A (algebraMap (Y₁).functionField Ω₁ z) =
          algebraMap (Y₂).functionField Ω₂ (ψ z)),
        (∀ γ : Gal(Ω₁/(Y₁).functionField),
          Φab (q₁ γ) = q₂ (GaloisCohomology.suppliedFieldIsoGaloisEquiv ψ A hA γ)) ∧
        ∃ (σ₀ : k ≃+* k) (f₀ : X₁ ≅ X₂),
          (∀ a : k, σ (algebraMap k κ a) = algebraMap k κ (σ₀ a)) ∧
          (f₀.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom σ₀.toRingHom) =
            j₁ ≫ c₁) ∧
          ∃ (s₀ : fiber (x₁ ≫ f₀.hom) ≅ fiber x₂)
            (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
            ∀ u : π₁ᵉᵗ(x₁),
              arithmeticFirstMk (π₂).toMonoidHom.ker
                  (tameProjection c₂ j₂ x₂
                    (continuousConjAut s₀ (fundamentalGroupHom f₀.hom x₁ u))) =
                b.val⁻¹ * firstEquivOfMarked sigma π₁ π₂ Φ hΦ
                  (arithmeticFirstMk (π₁).toMonoidHom.ker (tameProjection c₁ j₁ x₁ u)) *
                  b.val

/-- The same original marked mixed isomorphism is realized on the full
geometric abelian quotient and on the original arithmetic first quotient.
The geometric and original open-curve isomorphisms use one common ambient
closure map. On every original arithmetic representative, one element of
the target geometric kernel conjugates the actual scheme-induced map to
the first map induced by the given mixed isomorphism. The finite scalar
automorphism remains explicit; it is not required to be the identity. -/
theorem exists_original_finiteField_realization_of_marked
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    NativeFiniteFieldMarkedRealization k κ c₁ c₂ j₁ j₂ sigma Φ hΦ := by
  unfold NativeFiniteFieldMarkedRealization
  intro M₁ M₂ fieldAlgebra₁ fieldAlgebra₂ closure₁ closure₂ y₁ y₂ δ₁ δ₂ p₁ p₂ q₁ q₂
    Φab C₁' C₂' jbar₁ jbar₂
  classical
  let : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  obtain ⟨τ, v, _, σ, ψ, _, hcusp, hcoeff, hcommute, hcomap, _, _, hgeo, hNative⟩ :=
    exists_original_nativeRayRealization_of_marked
      k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  obtain ⟨t, ht, hfield, _, f, hf, hbase⟩ := hgeo
  let A := GaloisCohomology.suppliedFieldIsoClosureEquiv ψ Ω₁ Ω₂
  have hA (z : (Y₁).functionField) : A (algebraMap (Y₁).functionField Ω₁ z) =
      algebraMap (Y₂).functionField Ω₂ (ψ z) :=
    GaloisCohomology.suppliedFieldIsoClosureEquiv_algebraMap ψ Ω₁ Ω₂ z
  have hreal := markedGeometricAbelian_realization_of_nativeRays k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ σ ψ v hNative A hA
  have original := nativeOriginalFirstRealization_of_geometric k κ c₁ c₂ j₁ j₂
    sigma Φ hΦ τ v σ ψ A hNative hcoeff hcommute hcomap hcusp hA hreal
  exact ⟨σ, ψ, t, f, hcoeff, hcommute, ht, hfield, hf, hbase, A, hA, hreal, original⟩

/-- A marked isomorphism of tame mixed quotients reconstructs a semilinear
isomorphism of the original curves and their proper compactifications.
The same open-curve map induces the given
map on the arithmetic first quotient up to geometric inner conjugation. -/
theorem finiteField_tameMixed_curve_isomorphism
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    ∃ (τ : k ≃+* k) (t : C₁ ≅ C₂) (f : X₁ ≅ X₂)
      (coordinates : Γ(X₁, ⊤) ≃+* Γ(X₂, ⊤)),
      j₁ ≫ t.hom = f.hom ≫ j₂ ∧
      (t.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
      (f.hom ≫ (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = j₁ ≫ c₁) ∧
      coordinates.toRingHom = f.inv.appTop.hom ∧
      ∃ (s : fiber (x₁ ≫ f.hom) ≅ fiber x₂)
        (b : (arithmeticFirstProjection π₂).toMonoidHom.ker),
        ∀ u : π₁ᵉᵗ(x₁),
          arithmeticFirstMk (π₂).toMonoidHom.ker
              (tameProjection c₂ j₂ x₂
                (continuousConjAut s (fundamentalGroupHom f.hom x₁ u))) =
            b.val⁻¹ * firstEquivOfMarked sigma π₁ π₂ Φ hΦ
              (arithmeticFirstMk (π₁).toMonoidHom.ker (tameProjection c₁ j₁ x₁ u)) * b.val := by
  have native := exists_original_finiteField_realization_of_marked
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  unfold NativeFiniteFieldMarkedRealization at native
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, τ, f, _, hf, s, b, hfirst⟩ := native
  obtain ⟨t, ht, hbase⟩ := Scheme.exists_semilinear_compactificationIso c₁ c₂ j₁ j₂ f τ hf
  exact ⟨τ, t, f, (Scheme.Γ.mapIso f.symm.op).commRingCatIsoToRingEquiv,
    ht, hbase, hf, rfl, s, b, hfirst⟩

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
