module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricSemilocalEquivalence
public import Nyll.AnabelianGeometry.FunctionField.SemilocalFieldCompatibility
public import Nyll.AnabelianGeometry.FunctionField.CurveModelsFromMultiplicativeMap
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.GaloisCohomology.Topology.FiniteFieldGaloisCentralizer

/-! # Reconstruction of the geometric function field -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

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

omit [IsSepClosure k κ] [IsSepClosed κ]
    [IsIntegral C₁] [IsNormalIntegral C₁] [IsNormalIntegral X₁] [IsLocallyNoetherian X₁]
    [CompactSpace X₁] [QuasiSeparatedSpace X₁] [GeometricallyConnected c₁]
    [IsIntegral C₂] [IsNormalIntegral C₂] [IsNormalIntegral X₂] [IsLocallyNoetherian X₂]
    [CompactSpace X₂] [QuasiSeparatedSpace X₂] [GeometricallyConnected c₂] in
private theorem fieldEquiv_commutes_of_openPlaceEquiv
    (σ : κ ≃+* κ) (ψ : (Y₁).functionField ≃+* (Y₂).functionField)
    (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
    (f : (Y₁) ≅ (Y₂))
    (hval : ∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom)
    (hopenField : f.hom.denseFieldMap (Scheme.Hom.denseRange_of_isOpenImmersion f.hom) =
      ψ.symm.toRingHom) :
    let M₁ := originalGeometricOpenPairModel k κ c₁ j₁
    let M₂ := originalGeometricOpenPairModel k κ c₂ j₂
    let jbar₁ : (Y₁) ⟶ M₁.C := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
    let jbar₂ : (Y₂) ⟶ M₂.C := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
    let D₁ := M₁.openBoundaryPlaces jbar₁
    f.hom ≫ (jbar₂ ≫ M₂.toBase) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
        jbar₁ ≫ M₁.toBase →
    (∀ (γ : Gal(κ/k)) (W : Place κ (Y₁).functionField), W ∉ D₁ →
        v (coefficientBaseChangePlaceEquiv k κ (j₁ ≫ c₁) γ (jbar₁ ≫ M₁.toBase)
          (originalGeometricOpen_structure k κ c₁ j₁) W) =
          coefficientBaseChangePlaceEquiv k κ (j₂ ≫ c₂) γ (jbar₂ ≫ M₂.toBase)
            (originalGeometricOpen_structure k κ c₂ j₂) (v W)) →
    ∀ (γ : Gal(κ/k)) (a : (Y₁).functionField),
      ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ a) =
        coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ a) := by
  intro M₁ M₂ jbar₁ jbar₂ D₁ hbase hcoefficientG γ a
  classical
  let open₁ : IsOpenImmersion jbar₁ := originalGeometricOpen_isOpenImmersion k κ c₁ j₁
  let open₂ : IsOpenImmersion jbar₂ := originalGeometricOpen_isOpenImmersion k κ c₂ j₂
  let q₁ := jbar₁ ≫ M₁.toBase
  let q₂ := jbar₂ ≫ M₂.toBase
  have : SmoothOfRelativeDimension 1 q₁ := Inertia.smoothOpenCurve M₁.toBase jbar₁
  have : SmoothOfRelativeDimension 1 q₂ := Inertia.smoothOpenCurve M₂.toBase jbar₂
  let θ₁ := coefficientBaseChangeIso k κ (j₁ ≫ c₁) γ
  let θ₂ := coefficientBaseChangeIso k κ (j₂ ≫ c₂) γ
  let S : Spec (.of κ) ≅ Spec (.of κ) := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  let b := Spec.map (CommRingCat.ofHom γ.toRingHom)
  let V₁ := coefficientBaseChangePlaceEquiv k κ (j₁ ≫ c₁) γ q₁
    (originalGeometricOpen_structure k κ c₁ j₁)
  let V₂ := coefficientBaseChangePlaceEquiv k κ (j₂ ≫ c₂) γ q₂
    (originalGeometricOpen_structure k κ c₂ j₂)
  let push {U V : Scheme} (e : U ≅ V) (x : closedPoints U) : closedPoints V :=
    ⟨e.hom x.val, by
      change IsClosed ({e.hom x.val} : Set V)
      rw [← Set.image_singleton]
      exact e.hom.homeomorph.isClosedMap _ x.property⟩
  have hplace (x : closedPoints Y₁) :
      Inertia.closedPointPlace q₂ (push f x) = v (Inertia.closedPointPlace q₁ x) := by
    apply Place.ext
    have h := Inertia.closedPointPlace_iso_toValuationSubring q₂ q₁ f x
    change (Inertia.closedPointPlace q₂ (push f x)).toValuationSubring =
      (Inertia.closedPointPlace q₁ x).toValuationSubring.comap
        (f.hom.denseFieldMap (Scheme.Hom.denseRange_of_isOpenImmersion f.hom)) at h
    rw [hopenField] at h
    exact h.trans (hval (Inertia.closedPointPlace q₁ x)).symm
  have hq₁ : q₁ = Limits.pullback.fst (Spec.algebraMap k κ) (j₁ ≫ c₁) :=
    originalGeometricOpen_structure k κ c₁ j₁
  have hq₂ : q₂ = Limits.pullback.fst (Spec.algebraMap k κ) (j₂ ≫ c₂) :=
    originalGeometricOpen_structure k κ c₂ j₂
  have hθ₁ : θ₁.hom ≫ q₁ = q₁ ≫ b := by
    rw [hq₁]
    exact coefficientBaseChangeIso_hom_fst k κ (j₁ ≫ c₁) γ
  have hθ₂ : θ₂.hom ≫ q₂ = q₂ ≫ b := by
    rw [hq₂]
    exact coefficientBaseChangeIso_hom_fst k κ (j₂ ≫ c₂) γ
  have hfbase : f.hom ≫ q₂ = q₁ ≫ S.inv := by
    apply (Iso.eq_comp_inv S).2
    exact (Category.assoc f.hom q₂ S.hom).trans hbase
  have hcoeffcomm : b ≫ S.inv = S.inv ≫ b := by
    change Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom σ.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom γ.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg (fun r : κ →+* κ => Spec.map (CommRingCat.ofHom r))
    exact RingHom.ext fun z =>
      (GaloisCohomology.ringEquiv_commutes_galois_of_finite_base k κ σ.symm γ z).symm
  have hbasecomp : (θ₁.hom ≫ f.hom) ≫ q₂ = (f.hom ≫ θ₂.hom) ≫ q₂ := by
    calc
      _ = θ₁.hom ≫ (f.hom ≫ q₂) := Category.assoc _ _ _
      _ = θ₁.hom ≫ (q₁ ≫ S.inv) := congrArg (θ₁.hom ≫ ·) hfbase
      _ = (θ₁.hom ≫ q₁) ≫ S.inv := (Category.assoc _ _ _).symm
      _ = (q₁ ≫ b) ≫ S.inv := congrArg (· ≫ S.inv) hθ₁
      _ = (q₁ ≫ S.inv) ≫ b := by simp only [Category.assoc, hcoeffcomm]
      _ = (f.hom ≫ q₂) ≫ b := congrArg (· ≫ b) hfbase.symm
      _ = f.hom ≫ (q₂ ≫ b) := Category.assoc _ _ _
      _ = f.hom ≫ (θ₂.hom ≫ q₂) := congrArg (f.hom ≫ ·) hθ₂.symm
      _ = (f.hom ≫ θ₂.hom) ≫ q₂ := (Category.assoc _ _ _).symm
  have hscheme : θ₁.hom ≫ f.hom = f.hom ≫ θ₂.hom := by
    apply AlgebraicGeometry.ext_of_apply_eq q₂ Set.univ
      isOpen_univ.isLocallyClosed dense_univ ?_ hbasecomp
    intro x _ hx
    let x₀ : closedPoints Y₁ := ⟨x, hx⟩
    have hplace₁ : Inertia.closedPointPlace q₁ (push θ₁ x₀) =
        V₁ (Inertia.closedPointPlace q₁ x₀) := by
      apply Place.ext
      exact (Inertia.closedPointPlace_iso_toValuationSubring q₁ q₁ θ₁ x₀).trans
        (coefficientBaseChangePlaceEquiv_toValuationSubring k κ (j₁ ≫ c₁) γ q₁
          (originalGeometricOpen_structure k κ c₁ j₁) _).symm
    have hplace₂ : Inertia.closedPointPlace q₂ (push θ₂ (push f x₀)) =
        V₂ (Inertia.closedPointPlace q₂ (push f x₀)) := by
      apply Place.ext
      exact (Inertia.closedPointPlace_iso_toValuationSubring q₂ q₂ θ₂ (push f x₀)).trans
        (coefficientBaseChangePlaceEquiv_toValuationSubring k κ (j₂ ≫ c₂) γ q₂
          (originalGeometricOpen_structure k κ c₂ j₂) _).symm
    have hW : Inertia.closedPointPlace q₁ x₀ ∉ D₁ := by
      have hset := literalOpenPairModel_openBoundaryPlaces
        (Limits.pullback.fst (Spec.algebraMap k κ) c₁)
        (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
      change D₁ = _ at hset
      rw [hset]
      exact Inertia.closedPointPlace_not_mem_openSourceBoundary
        (Limits.pullback.fst (Spec.algebraMap k κ) c₁)
        (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁) x₀
    have hGalois := hcoefficientG γ (Inertia.closedPointPlace q₁ x₀) hW
    change v (V₁ (Inertia.closedPointPlace q₁ x₀)) =
      V₂ (v (Inertia.closedPointPlace q₁ x₀)) at hGalois
    have hplaces : Inertia.closedPointPlace q₂ (push f (push θ₁ x₀)) =
        Inertia.closedPointPlace q₂ (push θ₂ (push f x₀)) := by
      have hsource := congrArg (fun P : Place κ (Y₁).functionField => v P) hplace₁
      have htarget := congrArg (fun P : Place κ (Y₂).functionField => V₂ P) (hplace x₀).symm
      exact (hplace (push θ₁ x₀)).trans
        (hsource.trans (hGalois.trans (htarget.trans hplace₂.symm)))
    exact congrArg Subtype.val (Inertia.closedPointPlace_injective q₂ hplaces)
  have hfields :
      (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ).toRingHom.comp
          ψ.symm.toRingHom =
        ψ.symm.toRingHom.comp
          (coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ).toRingHom := by
    rw [← hopenField]
    let hd₁ := Scheme.Hom.denseRange_of_isOpenImmersion θ₁.hom
    let hd₂ := Scheme.Hom.denseRange_of_isOpenImmersion θ₂.hom
    let hdf := Scheme.Hom.denseRange_of_isOpenImmersion f.hom
    change (θ₁.hom.denseFieldMap hd₁).comp (f.hom.denseFieldMap hdf) =
      (f.hom.denseFieldMap hdf).comp (θ₂.hom.denseFieldMap hd₂)
    rw [functionFieldMap_comp_of_dense, functionFieldMap_comp_of_dense]
    congr 1
  apply ψ.symm.injective
  rw [ψ.symm_apply_apply]
  have h := RingHom.congr_fun hfields (ψ a)
  change coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ (ψ.symm (ψ a)) =
    ψ.symm (coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ a)) at h
  rwa [ψ.symm_apply_apply] at h

/-- Tamagawa additivity applies to the semilocal units reconstructed from
the same original marked mixed map. The resulting field equivalence acts
on all original places and agrees with every reconstructed geometric unit. -/
theorem exists_original_geometric_fieldEquiv_of_marked
    (sigma : Set ℕ) (hprime : ∃ ℓ ∈ sigma, ℓ.Prime ∧ IsUnit (ℓ : k))
    (hr : 3 ≤ Nat.card B₁)
    (Φ : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (hΦ : ∀ a, arithmeticProjection sigma π₂ (Φ a) = arithmeticProjection sigma π₁ a) :
    let _ : Algebra k X₁.functionField := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k X₂.functionField := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    let _ : MulAction Gal(κ/k) B₁ := geometricBoundaryAction k κ c₁ j₁
    let _ : MulAction Gal(κ/k) B₂ := geometricBoundaryAction k κ c₂ j₂
    let D₁ := (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₁ j₁)
    let D₂ := (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces
      (coefficientModelMap (Spec.algebraMap k κ) c₂ j₂)
    ∃ (τ : B₁ ≃ B₂) (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
      (ε : semilocalUnits D₁ ≃* semilocalUnits D₂) (σ : κ ≃+* κ)
      (ψ : (Y₁).functionField ≃+* (Y₂).functionField),
      (∀ (γ : Gal(κ/k)) s, τ (γ • s) = γ • τ s) ∧
      (∀ s, v (originalGeometricBoundaryEquiv k κ c₁ j₁ s).val =
        (originalGeometricBoundaryEquiv k κ c₂ j₂ (τ s)).val) ∧
      (∀ a : κ, ψ (algebraMap κ (Y₁).functionField a) =
        algebraMap κ (Y₂).functionField (σ a)) ∧
      (∀ (γ : Gal(κ/k)) (z : (Y₁).functionField),
        ψ (coefficientBaseChangeFunctionFieldEquiv k κ (j₁ ≫ c₁) γ z) =
          coefficientBaseChangeFunctionFieldEquiv k κ (j₂ ≫ c₂) γ (ψ z)) ∧
      (∀ W, (v W).toValuationSubring = W.toValuationSubring.comap ψ.symm.toRingHom) ∧
      (∀ W f, (v W).ord (ψ f) = W.ord f) ∧
      (∀ a : semilocalUnits D₁, ψ (a.val : (Y₁).functionField) =
        ((ε a).val : (Y₂).functionField)) ∧
      (let M₁ := originalGeometricOpenPairModel k κ c₁ j₁
       let M₂ := originalGeometricOpenPairModel k κ c₂ j₂
       let jbar₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
       let jbar₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
       ∃ t : M₁.C ≅ M₂.C,
         (t.hom ≫ M₂.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = M₁.toBase) ∧
         (∀ (hdense : DenseRange t.hom) z,
           t.hom.denseFieldMap hdense (M₂.ffEquiv z) = M₁.ffEquiv (ψ.symm z)) ∧
         (∀ x : closedPoints M₁.C,
           t.hom x.val = (M₂.placeEquiv.symm (v (M₁.placeOfPoint x))).val) ∧
         ∃ f : (Y₁) ≅ (Y₂),
           f.hom ≫ jbar₂ = jbar₁ ≫ t.hom ∧
           f.hom ≫ (jbar₂ ≫ M₂.toBase) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
             jbar₁ ≫ M₁.toBase) ∧
      ∃ (E₀ : IntermediateField k κ) (_ : FiniteDimensional k E₀),
        NativeGeometricSemilocalStageComparison k κ c₁ c₂ j₁ j₂ sigma Φ hΦ v ε E₀ := by
  intro originalCoefficient₁ originalCoefficient₂ action₁ action₂ D₁ D₂
  classical
  let M₁ := originalGeometricOpenPairModel k κ c₁ j₁
  let M₂ := originalGeometricOpenPairModel k κ c₂ j₂
  let jbar₁ : (Y₁) ⟶ M₁.C := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
  let jbar₂ : (Y₂) ⟶ M₂.C := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
  let open₁ : IsOpenImmersion jbar₁ := originalGeometricOpen_isOpenImmersion k κ c₁ j₁
  let open₂ : IsOpenImmersion jbar₂ := originalGeometricOpen_isOpenImmersion k κ c₂ j₂
  have finite₁ := @CurveModel.openBoundaryPlaces_finite κ _ _ _ _ M₁ (Y₁)
    inferInstance jbar₁ open₁
  have finite₂ := @CurveModel.openBoundaryPlaces_finite κ _ _ _ _ M₂ (Y₂)
    inferInstance jbar₂ open₂
  let T₁ : Finset (Place κ (Y₁).functionField) := finite₁.toFinset
  let T₂ : Finset (Place κ (Y₂).functionField) := finite₂.toFinset
  have hT₁ : (T₁ : Set (Place κ (Y₁).functionField)) = D₁ :=
    finite₁.coe_toFinset
  have hT₂ : (T₂ : Set (Place κ (Y₂).functionField)) = D₂ :=
    finite₂.coe_toFinset
  have hcard : 3 ≤ T₁.card := by
    have h : 3 ≤ Nat.card D₁ := (Nat.card_congr
      (originalGeometricBoundaryEquiv k κ c₁ j₁)) ▸ hr
    rw [← hT₁] at h
    change 3 ≤ Nat.card ↥T₁ at h
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    exact h
  have hglobal := exists_original_geometric_semilocalEquiv_of_marked
    k κ c₁ c₂ j₁ j₂ sigma hprime hr Φ hΦ
  obtain ⟨τ, v, ε, hτ, hcusp, hord, hunit, hcoefficientG, hNative⟩ := hglobal
  let sourceBoundary : semilocalUnits (↑T₁ : Set (Place κ (Y₁).functionField)) ≃*
      semilocalUnits D₁ := MulEquiv.subgroupCongr (congrArg semilocalUnits hT₁)
  let targetBoundary : semilocalUnits (↑T₂ : Set (Place κ (Y₂).functionField)) ≃*
      semilocalUnits D₂ := MulEquiv.subgroupCongr (congrArg semilocalUnits hT₂)
  let εT := sourceBoundary.trans (ε.trans targetBoundary.symm)
  have hordT (W : Place κ (Y₁).functionField)
      (a : semilocalUnits (↑T₁ : Set (Place κ (Y₁).functionField))) :
      (v W).ord ((εT a).val : (Y₂).functionField) = W.ord (a.val : (Y₁).functionField) :=
    hord W (sourceBoundary a)
  have : IsCurveOver κ (Y₁).functionField :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      M₁.toBase M₁.ffEquiv M₁.ffEquiv_algebraMap
  have : IsCurveOver κ (Y₂).functionField :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      M₂.toBase M₂.ffEquiv M₂.ffEquiv_algebraMap
  have : Algebra.EssFiniteType κ (Y₁).functionField := by
    let : Algebra κ M₁.C.functionField := M₁.functionFieldAlgebra
    exact (Algebra.EssFiniteType.iff_of_algEquiv M₁.ffAlgEquiv).mpr
      (essFiniteType_functionField M₁.toBase)
  have : Algebra.EssFiniteType κ (Y₂).functionField := by
    let : Algebra κ M₂.C.functionField := M₂.functionFieldAlgebra
    exact (Algebra.EssFiniteType.iff_of_algEquiv M₂.ffAlgEquiv).mpr
      (essFiniteType_functionField M₂.toBase)
  obtain ⟨P, hP⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hcard)
  have hnonempty₂ : T₂.Nonempty := ⟨v P,
    (mem_boundary_iff_mem_of_semilocalUnits_order T₁ T₂ εT v hordT P).mp hP⟩
  have hdegree₁ : P.deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed P
  have hdegree₂ : (v P).deg = 1 := IsCurveOver.deg_eq_one_of_isAlgClosed (v P)
  have hC₁ : ConstantsAreBase κ (Y₁).functionField :=
    constantsAreBase_of_exists_isRational P (P.isRational_iff_deg_eq_one.mpr hdegree₁)
      (hdegree₁.symm ▸ one_ne_zero)
  have hC₂ : ConstantsAreBase κ (Y₂).functionField :=
    constantsAreBase_of_exists_isRational (v P) ((v P).isRational_iff_deg_eq_one.mpr hdegree₂)
      (hdegree₂.symm ▸ one_ne_zero)
  have hunitForward : ∀ W ∈ T₁, ∀ a : semilocalUnits (T₁ : Set (Place κ (Y₁).functionField)),
      W.HasValue (a.val : (Y₁).functionField) 1 →
        (v W).HasValue ((εT a).val : (Y₂).functionField) 1 := by
    intro W hW a ha
    have hWD : W ∈ D₁ :=
      Eq.mp (congrArg (fun S : Set (Place κ (Y₁).functionField) => W ∈ S) hT₁) hW
    exact (hunit W hWD (sourceBoundary a)).mp ha
  let σ : κ ≃+* κ := AnabelianGeometry.FunctionField.semilocalConstantRingEquiv
    hC₁ hC₂ T₁ T₂ hcard hnonempty₂ εT v hordT hunitForward
  obtain ⟨ψ, hψ, _⟩ := AnabelianGeometry.FunctionField.existsUnique_fieldEquiv_of_semilocalUnits
    hC₁ hC₂ T₁ T₂ hcard hnonempty₂ εT v hordT hunitForward
  have hboundary (W : Place κ (Y₁).functionField) :
      W ∈ M₁.openBoundaryPlaces jbar₁ ↔ v W ∈ M₂.openBoundaryPlaces jbar₂ := by
    change W ∈ D₁ ↔ v W ∈ D₂
    rw [← hT₁, ← hT₂]
    exact mem_boundary_iff_mem_of_semilocalUnits_order T₁ T₂ εT v hordT W
  obtain ⟨t, ht, hfield⟩ :=
    CurveModel.exists_semilinear_iso_functionFieldMap_eq σ ψ hψ.1 M₁ M₂
  have hpoint := CurveModel.iso_apply_closedPoint_of_functionFieldMap
    ψ v hψ.2.2.1 M₁ M₂ t hfield
  obtain ⟨f, hf⟩ := @AnabelianGeometry.FunctionField.exists_openIso_of_modelIso_place_map
    κ κ _ _ (Y₁).functionField (Y₂).functionField _ _ _ _ M₁ M₂ v t hpoint (Y₁) (Y₂)
    inferInstance inferInstance jbar₁ jbar₂ open₁ open₂ hboundary
  have hbase : f.hom ≫ (jbar₂ ≫ M₂.toBase) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) = jbar₁ ≫ M₁.toBase := by
    calc
      f.hom ≫ (jbar₂ ≫ M₂.toBase) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) =
          (f.hom ≫ jbar₂) ≫ M₂.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
        simp only [Category.assoc]
      _ = (jbar₁ ≫ t.hom) ≫ M₂.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
        rw [hf]
      _ = jbar₁ ≫ M₁.toBase := by rw [Category.assoc, ht]
  have hopenField : f.hom.denseFieldMap
      (Scheme.Hom.denseRange_of_isOpenImmersion f.hom) = ψ.symm.toRingHom := by
    have hsource := literalOpenPairModel_openIso_genericSource
      (Limits.pullback.fst (Spec.algebraMap k κ) c₁)
      (Limits.pullback.fst (Spec.algebraMap k κ) c₂)
      jbar₁ jbar₂ ψ t f hf hfield
    have h : CommRingCat.ofHom (f.hom.denseFieldMap
        (Scheme.Hom.denseRange_of_isOpenImmersion f.hom)) =
        CommRingCat.ofHom ψ.symm.toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono ((Y₂).fromSpecStalk (genericPoint Y₂))).mp
      exact (Spec_functionFieldMap_fromSpecStalk f.hom
        (Scheme.Hom.denseRange_of_isOpenImmersion f.hom)).trans hsource
    exact congrArg CommRingCat.Hom.hom h
  have hcommute := fieldEquiv_commutes_of_openPlaceEquiv k κ c₁ c₂ j₁ j₂
    σ ψ v f hψ.2.1 hopenField hbase hcoefficientG
  have hunits (a : semilocalUnits D₁) :
      ψ (a.val : (Y₁).functionField) = ((ε a).val : (Y₂).functionField) := by
    let aT := sourceBoundary.symm a
    calc
      _ = ψ (aT.val : (Y₁).functionField) := rfl
      _ = ((εT aT).val : (Y₂).functionField) := hψ.2.2.2 aT
      _ = ((ε a).val : (Y₂).functionField) := by
        change ((ε (sourceBoundary (sourceBoundary.symm a))).val : (Y₂).functionField) = _
        rw [sourceBoundary.apply_symm_apply]
  exact ⟨τ, v, ε, σ, ψ, hτ, hcusp, hψ.1, hcommute, hψ.2.1, hψ.2.2.1, hunits,
    ⟨t, ht, hfield, hpoint, f, hf, hbase⟩, hNative⟩

end OriginalNativeCuspRayUnits

end EtaleFundamentalGroups.Tame
