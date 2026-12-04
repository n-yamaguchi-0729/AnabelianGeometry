module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SelectedGenusZeroPeripheralCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.MatchedFiniteModelRadicalPreparation
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NormalizedFiniteModelProjectiveDescent
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroNormalizedRealization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralRealizationFacts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroNormalizedMarkedModel
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OriginalPeripheralPrimaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.NormalizedPrimaryScalarFromOriginal
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NormalizedFiniteModelBoundaryMatching
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NormalizedCyclicReconstructionBridge
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NormalizedConstantCoverCalibration
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedRationalModelPrimaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelInclusion
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimageData
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicMarkedRecoveryAssembly
public import Nyll.AnabelianGeometry.KummerTheory.CyclicKummerDegree

/-! # Existence of the curve isomorphism from a marked metabelian isomorphism -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.KummerTheory
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.FiniteField.ArithmeticSection ProCGroups ProCGroups.ProC ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia
open scoped MetabelianGeometry RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem boundaryMatching_reindex_action {U V : Type}
    {S S' : Set U} {T T' : Set V} (hS : S = S') (hT : T = T')
    (f : U → U) (g : V → V) (τ : S ≃ T)
    (hf : ∀ v, v ∈ S ↔ f v ∈ S) (hg : ∀ w, w ∈ T ↔ g w ∈ T)
    (hτ : ∀ v : S, τ ⟨f v.val, (hf v.val).mp v.property⟩ =
      ⟨g (τ v).val, (hg (τ v).val).mp (τ v).property⟩) :
    let d₁ := Set.equivOfEq hS
    let d₂ := Set.equivOfEq hT
    let τ' := d₁.symm.trans (τ.trans d₂)
    ∃ (hf' : ∀ v, v ∈ S' ↔ f v ∈ S') (hg' : ∀ w, w ∈ T' ↔ g w ∈ T'),
      ∀ v : S', τ' ⟨f v.val, (hf' v.val).mp v.property⟩ =
        ⟨g (τ' v).val, (hg' (τ' v).val).mp (τ' v).property⟩ := by
  subst S'
  subst T'
  exact ⟨hf, hg, hτ⟩

private theorem continuousMulEquiv_toMonoidHom_apply {G H : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (g : G) : e.toMonoidHom g = e g := rfl

private theorem selectedBoundary_parameters_and_galois
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Λ₁ Λ₂ Ω₁ Ω₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra X.toScheme.functionField Ω₁] [Algebra Y.toScheme.functionField Ω₂]
    {x : Spec (.of Λ₁) ⟶ X.toScheme} {y : Spec (.of Λ₂) ⟶ Y.toScheme}
    (P : GenusZeroPeripheralModel X x Ω₁) (Q : GenusZeroPeripheralModel Y y Ω₂)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
    (A : GenusZeroFiniteRationalModel k E X.compactificationToBase X.openCurve)
    (B : GenusZeroFiniteRationalModel k E Y.compactificationToBase Y.openCurve)
    (ell : ℕ) [Fact ell.Prime]
    (Φ : OverQuotientEquiv (X.metabelianMarking P.arithmeticPoint ell).toMonoidHom
      (Y.metabelianMarking Q.arithmeticPoint ell).toMonoidHom)
    (h : P.selectedCorrespondence Q ell Φ) :
    let κ := AlgebraicClosure k
    let M := projectiveLineRatFuncModel κ
    let j₁ := finiteRationalModelBoundaryChart k E κ X.toBase A.labels A.openIso A.openBase
    let j₂ := finiteRationalModelBoundaryChart k E κ Y.toBase B.labels B.openIso B.openBase
    ∀ (hP : P.chart = j₁) (hQ : Q.chart = j₂),
    let d₁ := Set.equivOfEq (congrArg M.openBoundaryPlaces hP)
    let d₂ := Set.equivOfEq (congrArg M.openBoundaryPlaces hQ)
    ∃ (τ : M.openBoundaryPlaces P.chart ≃ M.openBoundaryPlaces Q.chart)
      (e : Multiplicative ℤ_[ell] ≃ₜ*
        ((primeToRootsSystem κ κ).inverseLimit ⧸
          proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
      (u : ℤ_[ell]ˣ),
      finiteRationalModelBoundaryGaloisEquivariant k E κ
        X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve A B
        P.properIso Q.properIso (d₁.symm.trans (τ.trans d₂)) ∧
      ∀ w : M.openBoundaryPlaces P.chart,
        ∃ d : (Y.metabelianMarking Q.arithmeticPoint ell).toMonoidHom.ker, ∀ z : ℤ_[ell],
          MulAut.conj d.val (Φ.val (P.retainedBoundaryParameter ell w
            (e (Multiplicative.ofAdd z))).val) =
          (Q.retainedBoundaryParameter ell (τ w) (e (Multiplicative.ofAdd (u.val * z)))).val := by
  intro κ M j₁ j₂ hP hQ d₁ d₂
  obtain ⟨τ, e, u, _, hGal, hLocal⟩ := h
  refine ⟨τ, e, u, ?_, ?_⟩
  · intro γ
    obtain ⟨θ₁, θ₂, g₁, g₂, hθ₁, hθ₂, hS₁, hS₂, hτ⟩ := hGal γ
    have hSet₁ : M.openBoundaryPlaces P.chart = M.openBoundaryPlaces j₁ :=
      congrArg M.openBoundaryPlaces hP
    have hSet₂ : M.openBoundaryPlaces Q.chart = M.openBoundaryPlaces j₂ :=
      congrArg M.openBoundaryPlaces hQ
    obtain ⟨h₁, h₂, hNew⟩ :=
      boundaryMatching_reindex_action hSet₁ hSet₂ (g₁ • ·) (g₂ • ·) τ hS₁ hS₂ hτ
    with_reducible exact ⟨θ₁, θ₂, g₁, g₂, hθ₁, hθ₂, h₁, h₂, hNew⟩
  · intro w
    obtain ⟨d, atD⟩ := hLocal w
    let atPrimes := atD.choose_spec.choose_spec
    let : Algebra Y.geometricScheme.functionField Ω₂ := Q.functionAlgebra
    let yGeom := Y.geometricScheme.genericExtensionMorphism Ω₂
    let intoKernel := geometricProPMetabelianKernelEquiv k κ Y.toScheme Y.toBase yGeom ell
    refine ⟨intoKernel d, ?_⟩
    intro z
    have hNative := atPrimes.2.2.2.2.2.2 z
    unfold GenusZeroPeripheralModel.retainedBoundaryParameter
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply,
      continuousMulEquiv_toMonoidHom_apply] at hNative
    delta GenusZeroPeripheralModel.arithmeticPoint at hNative ⊢
    dsimp only [intoKernel, yGeom, κ] at hNative ⊢
    with_reducible exact hNative

private abbrev coordinateBoundaryPlaceEquiv {κ F : Type}
    [Field κ] [Field F] [Algebra κ F] (M : CurveModel κ F)
    {U V : Scheme} (j₀ : U ⟶ M.C) (jV : V ⟶ M.C)
    (B : U ≅ V) (H : M.C ≅ M.C) (hJ : B.hom ≫ jV = j₀ ≫ H.hom) :
    M.openBoundaryPlaces j₀ ≃ M.openBoundaryPlaces jV :=
  (boundaryPlaceEquivOfModelIso M M j₀ (B.hom ≫ jV) H (Iso.refl U)
    ((Category.id_comp _).trans hJ)).trans
      (Set.equivOfEq (openBoundaryPlaces_comp_iso M B jV))

private theorem boundaryPlaceEquiv_reindexed {κ F : Type}
    [Field κ] [Field F] [Algebra κ F] (M : CurveModel κ F)
    {U V : Scheme} (j₀ j₁ : U ⟶ M.C) (jV : V ⟶ M.C)
    (B : U ≅ V) (H : M.C ≅ M.C)
    (h₀ : j₀ = j₁) (h₁ : B.hom ≫ jV = j₁ ≫ H.hom)
    (hJ : B.hom ≫ jV = j₀ ≫ H.hom) (w : M.openBoundaryPlaces j₀) :
    let E := Set.equivOfEq (openBoundaryPlaces_comp_iso M B jV)
    let K := boundaryPlaceEquivOfModelIso M M j₁ (B.hom ≫ jV) H (Iso.refl U)
      ((Category.id_comp _).trans h₁)
    let d := Set.equivOfEq (congrArg M.openBoundaryPlaces h₀)
    coordinateBoundaryPlaceEquiv M j₀ jV B H hJ w = (d.trans (K.trans E)) w := by
  intro E K d
  apply Subtype.ext
  rfl

private theorem normalized_primaryParameter_of_original
    {k : Type} [Field k] [CharZero k] {X : GenusZeroHyperbolicCurve k}
    {Λ Ω : Type} [Field Λ] [IsSepClosed Λ] [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω]
    [Algebra X.toScheme.functionField Ω]
    {x : Spec (.of Λ) ⟶ X.toScheme} (P : GenusZeroPeripheralModel X x Ω)
    (L : IntermediateField k (AlgebraicClosure k)) [Field.FG L] [Infinite L]
    [IsSepClosure L (AlgebraicClosure k)] [IsAlgClosure L (AlgebraicClosure k)]
    (s : Finset (Projectivization L (L × L))) (hs : 3 ≤ s.card)
    (B : X.geometricScheme ≅ originalFieldGeometricScheme L (AlgebraicClosure k) s)
    [Algebra (originalFieldGeometricScheme L (AlgebraicClosure k) s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme L (AlgebraicClosure k) s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime] :
    let κ := AlgebraicClosure k
    let M := projectiveLineRatFuncModel κ
    let V := originalFieldGeometricScheme L κ s
    let jV := rationalConfigurationBaseChangeChart L κ s
    let _ : Algebra X.geometricScheme.functionField Ω := P.functionAlgebra
    let _ : Algebra κ Ω := P.coefficientAlgebra
    let u := X.geometricScheme.genericExtensionMorphism Ω
    let v := V.genericExtensionMorphism Ω
    let t := pullback.snd (specMap k κ) X.toBase
    let q := arithmeticFundamentalGroupHom k κ X.toBase (u ≫ t)
    let p := arithmeticProPMetabelianProjection ell q
    let qV := rationalConfigurationArithmeticProjection L κ s Ω
    let : CompactSpace qV.toMonoidHom.ker := by
      let : T1Space Gal(κ/L) :=
        @T2Space.t1Space Gal(κ/L) (krullTopology L κ)
          (krullTopology_t2 (K := L) (L := κ))
      exact ContinuousMonoidHom.compactSpace_ker qV
    let r := rationalConfigurationRetainedProjection L κ s Ω ell
    ∀ (_hAmbient : namedBaseTransportAmbientAlgebra B.symm Ω = P.functionAlgebra)
      (_hCoeff : v ≫ pullback.fst (specMap L κ) ((rationalConfigurationOpen s).ι ≫ π L 1) =
        ξ κ Ω)
      (H : M.C ≅ M.C) (_hH : H.hom ≫ M.toBase = M.toBase)
      (hJ : B.hom ≫ jV = P.chart ≫ H.hom)
      (I : Subgroup Gal(κ/k)) (i : Gal(κ/L) →* Gal(κ/k))
      (hi : Function.Injective i) (S : MarkedModelPreimage p r.toMonoidHom I i)
      (d : ArithmeticProPMetabelianQuotient ell q) (δ : Gal(κ/L)) (_hd : p d = i δ)
      (huv : u ≫ B.hom = v),
    (∀ g : π₁ᵉᵗ(u),
      (S.equiv (arithmeticProPMetabelianMk ell qV (rationalConfigurationGeometricInclusion L κ s Ω
        (namedModelPointedGroupEquiv B u v huv g)))).val =
          d * arithmeticProPMetabelianMk ell q (fundamentalGroupHom t u g) * d⁻¹) →
    ∀ (e : Multiplicative ℤ_[ell] ≃ₜ* ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
      (w : M.openBoundaryPlaces P.chart) (z : ℤ_[ell]),
    let ρ := coordinateBoundaryPlaceEquiv M P.chart jV B H hJ
    let χ := cyclotomicCharacter κ ell δ.toRingEquiv
    TopologicalAbelianization.mk _ (S.geometricKernelEquiv p r.toMonoidHom I i hi
      (rationalConfigurationRetainedKernelEquiv L κ s Ω ell
        ((rationalConfigurationMetabelianBoundaryParameter L κ s hs Ω ell (ρ w)).val
          (e (Multiplicative.ofAdd z))))) =
      TopologicalAbelianization.mk _ (P.retainedBoundaryParameter ell w
        (e (Multiplicative.ofAdd (χ.val * z)))) := by
  intro κ M V jV AU AK u v t q p qV compactV r hAmbient hCoeff H hH hJ I i hi S
    d δ hd huv hm e w z ρ χ
  let : IsOpenImmersion P.chart := P.isOpen
  let : CompactSpace X.geometricScheme := P.isCompact
  let : Module.IsTorsionFree X.geometricScheme.functionField Ω :=
    DivisionSemiring.to_moduleIsTorsionFree
  let : IsAlgClosure X.geometricScheme.functionField Ω := P.functionClosure
  have hConstants := rationalConfigurationConstantAmbientAlgebra_eq_of_point L κ Ω s hCoeff
  let compare :=
    alignedRationalModel_primaryParameter_of_coordinateChange k L κ X.toBase s hs B Ω ell
  let atOriginalFields := compare P.functionAlgebra P.coefficientAlgebra hAmbient hConstants
  let atOriginalChart := atOriginalFields P.chart H hH hJ P.chartBase
    P.geometricCoefficient P.boundaryPrimeFamily.val P.boundaryPrimeFamily.property
  have eqAtPlace := atOriginalChart I i hi S d δ hd huv hm e w z
  unfold GenusZeroPeripheralModel.retainedBoundaryParameter
  delta GenusZeroPeripheralModel.arithmeticPoint
  dsimp only [p, q, u, t, ρ, χ] at eqAtPlace ⊢
  with_reducible exact eqAtPlace

private theorem exists_conjugacy_equation {G Γ T : Type*} [Group G] [Group Γ]
    [TopologicalSpace G] [TopologicalSpace Γ] (q : G →ₜ* Γ) (f g : T → G)
    (h : ∃ d : q.toMonoidHom.ker, ∀ z : T, MulAut.conj d.val (f z) = g z) :
    ∃ d : G, q d = 1 ∧ ∀ z : T, d * f z * d⁻¹ = g z := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d.val, d.property, hd⟩

private theorem genusZeroCurveIso_of_normalizedModels
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Λ₁ Λ₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    (x : Spec (.of Λ₁) ⟶ X.toScheme) (y : Spec (.of Λ₂) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime]
    (Φ : OverQuotientEquiv πᵐ[ell](X, x).toMonoidHom πᵐ[ell](Y, y).toMonoidHom)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
    (A : GenusZeroFiniteRationalModel k E X.compactificationToBase X.openCurve)
    (B : GenusZeroFiniteRationalModel k E Y.compactificationToBase Y.openCurve)
    (P : GenusZeroPeripheralModel X x (AlgebraicClosure X.toScheme.functionField))
    (Q : GenusZeroPeripheralModel Y y (AlgebraicClosure Y.toScheme.functionField)) :
    let κ := AlgebraicClosure k
    let M := projectiveLineRatFuncModel κ
    let Φ₀ := ((P.markedPointChange ell).symm.trans Φ).trans (Q.markedPointChange ell)
    let j₁ := finiteRationalModelBoundaryChart k E κ X.toBase A.labels A.openIso A.openBase
    let j₂ := finiteRationalModelBoundaryChart k E κ Y.toBase B.labels B.openIso B.openBase
    ∀ (hP : P.chart = j₁) (hQ : Q.chart = j₂)
      (τ : M.openBoundaryPlaces P.chart ≃ M.openBoundaryPlaces Q.chart)
      (e : Multiplicative ℤ_[ell] ≃ₜ*
        ((primeToRootsSystem κ κ).inverseLimit ⧸
          proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
      (u : ℤ_[ell]ˣ),
    let d₁ := Set.equivOfEq (congrArg M.openBoundaryPlaces hP)
    let d₂ := Set.equivOfEq (congrArg M.openBoundaryPlaces hQ)
    let τE : M.openBoundaryPlaces j₁ ≃ M.openBoundaryPlaces j₂ := d₁.symm.trans (τ.trans d₂)
    finiteRationalModelBoundaryGaloisEquivariant k E κ
        X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve A B
        P.properIso Q.properIso τE →
      (∀ w : M.openBoundaryPlaces P.chart,
        ∃ d : (Y.metabelianMarking Q.arithmeticPoint ell).toMonoidHom.ker, ∀ z : ℤ_[ell],
          MulAut.conj d.val (Φ₀.val (P.retainedBoundaryParameter ell w
            (e (Multiplicative.ofAdd z))).val) =
          (Q.retainedBoundaryParameter ell (τ w) (e (Multiplicative.ofAdd (u.val * z)))).val) →
      MatchedFiniteModelRadicalData k κ E (ell ^ cyclicKummerExponent ell)
        X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve A B τE →
      ∃ I : X.toScheme ≅ Y.toScheme, X.Realizes Y x y ell I Φ := by
  classical
  intro κ M Φ₀ j₁ j₂ hP hQ τ e u d₁ d₂ τE hGalE hParameter hR
  let Ω₁ := AlgebraicClosure X.toScheme.functionField
  let Ω₂ := AlgebraicClosure Y.toScheme.functionField
  let xGeom : Spec (.of Ω₁) ⟶ X.geometricScheme := by
    let : Algebra X.geometricScheme.functionField Ω₁ := P.functionAlgebra
    exact X.geometricScheme.genericExtensionMorphism Ω₁
  let yGeom : Spec (.of Ω₂) ⟶ Y.geometricScheme := by
    let : Algebra Y.geometricScheme.functionField Ω₂ := Q.functionAlgebra
    exact Y.geometricScheme.genericExtensionMorphism Ω₂
  let p := arithmeticProPMetabelianProjection ell
    (arithmeticFundamentalGroupHom k κ X.toBase
      (xGeom ≫ pullback.snd (specMap k κ) X.toBase))
  let q := arithmeticProPMetabelianProjection ell
    (arithmeticFundamentalGroupHom k κ Y.toBase
      (yGeom ≫ pullback.snd (specMap k κ) Y.toBase))
  let l₁ := finiteRationalModelBoundaryLabels k E κ X.toBase A.labels A.openIso A.openBase
  let l₂ := finiteRationalModelBoundaryLabels k E κ Y.toBase B.labels B.openIso B.openBase
  let σ := finiteRationalModelBoundaryMatching k E κ
    X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve A B τE
  have hσ (v : A.labels) : τE (l₁ v) = l₂ (σ v) := (l₂.apply_symm_apply _).symm
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let r₀ := cyclicKummerExponent ell
  have hm := three_le_cyclicKummerDegree ell (Fact.out : ell.Prime)
  unfold MatchedFiniteModelRadicalData at hR
  obtain ⟨A', B', a, b, σ', F, G, t₀, hFA, hGB, hF, hG, hσ', L, hEL,
    hμ, hμκ, hRoots, hzero, hinfinity, hone, hzero', hinfinity', hone'⟩ := hR
  let inc := IntermediateField.inclusion ((FiniteGaloisIntermediateField.le_iff E L).mp hEL)
  let : Algebra E L := inc.toRingHom.toAlgebra
  let : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq (fun z => (inc.commutes z).symm)
  let : IsScalarTower E L κ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let : Field.FG L := FieldTheory.fg_of_finiteDimensional k L (inferInstance : Field.FG k)
  let : IsAlgClosure L κ :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) (L := L) (A := κ)⟩
  let : IsSepClosure L κ := inferInstance
  let : HasEnoughRootsOfUnity L (ell ^ r₀) := hμ
  let : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    constantField_specMap_isFiniteEtale k L
  let AL := GenusZeroFiniteRationalModel.scalarExtension k E L
    X.compactificationToBase X.openCurve A'
  let BL := GenusZeroFiniteRationalModel.scalarExtension k E L
    Y.compactificationToBase Y.openCurve B'
  let σL := configurationScalarExtensionMatching E L σ'
  let tL : Fin 3 ↪ AL.labels := t₀.trans (a.trans
    (configurationScalarExtensionLabels E L A'.labels)).toEmbedding
  let : T2Space Gal(κ/L.toIntermediateField) :=
    krullTopology_t2 (K := L.toIntermediateField) (L := κ)
  apply with_genusZeroNormalizedMarkedModel P L.toIntermediateField AL ell
  intro κ₁ f₁ U₁ VL₁ J₁ hJ₁' c₁' YL₁ TL₁ JLκ₁ BLκ₁ iYL₁
    AU₁ Aκ₁ Ak₁ tower₁ uL₁ u₀₁ t₁ aL₁ AY₁ AV₁ torsV₁ vL₁
    hV₁ hAmbient₁ hCoeff₁ huv₁ q₁ r₁ qV₁ F₁ H₁' i₁ D₁ c₁ δ₁ S₁ hmk₁ hδ₁
  apply with_genusZeroNormalizedMarkedModel Q L.toIntermediateField BL ell
  intro κ₂ f₂ U₂ VL₂ J₂ hJ₂' c₂' YL₂ TL₂ JLκ₂ BLκ₂ iYL₂
    AU₂ Aκ₂ Ak₂ tower₂ uL₂ u₀₂ t₂ aL₂ AY₂ AV₂ torsV₂ vL₂
    hV₂ hAmbient₂ hCoeff₂ huv₂ q₂ r₂ qV₂ F₂ H₂' i₂ D₂ c₂ δ₂ S₂ hmk₂ hδ₂
  let : IsAlgClosure VL₁.functionField Ω₁ := hV₁
  let : IsAlgClosure VL₂.functionField Ω₂ := hV₂
  let HL := (nativeConstantCoverFixingGroup k κ L.toIntermediateField).toSubgroup
  let ιL := (nativeConstantCoverRestriction k κ L.toIntermediateField).toMonoidHom
  have hιL := nativeConstantCoverRestriction_injective k κ L.toIntermediateField
  let pL := rationalConfigurationRetainedProjection L κ AL.labels Ω₁ ell
  let qL := rationalConfigurationRetainedProjection L κ BL.labels Ω₂ ell
  let βL := Φ₀.transportThroughMarkedModels p q HL pL.toMonoidHom qL.toMonoidHom ιL hιL S₁ S₂
  let v₁ := cyclotomicCharacter κ ell δ₁.toRingEquiv
  let v₂ := cyclotomicCharacter κ ell δ₂.toRingEquiv
  let uL := v₂⁻¹ * u * v₁
  let τL := (rationalConfigurationBoundaryPlaceEquiv L κ AL.labels).symm.trans
    (σL.trans (rationalConfigurationBoundaryPlaceEquiv L κ BL.labels))
  let n₁ := finiteRationalModelNormalizedPlaceEquiv k E L κ X.compactificationToBase
    X.openCurve A A' F hFA
  let n₂ := finiteRationalModelNormalizedPlaceEquiv k E L κ Y.compactificationToBase
    Y.openCurve B B' G hGB
  let b₁ := finiteRationalModelBarePlaceEquiv k L κ X.toBase AL.labels AL.openIso AL.openBase
  let b₂ := finiteRationalModelBarePlaceEquiv k L κ Y.toBase BL.labels BL.openIso BL.openBase
  let ρ₁ := d₁.trans (n₁.trans b₁)
  let ρ₂ := d₂.trans (n₂.trans b₂)
  let f₀ (w : M.openBoundaryPlaces P.chart) (z : ℤ_[ell]) :=
    TopologicalAbelianization.mk p.toMonoidHom.ker
      (P.retainedBoundaryParameter ell w (e (Multiplicative.ofAdd z)))
  let g₀ (w : M.openBoundaryPlaces Q.chart) (z : ℤ_[ell]) :=
    TopologicalAbelianization.mk q.toMonoidHom.ker
      (Q.retainedBoundaryParameter ell w (e (Multiplicative.ofAdd z)))
  let hOld (w : M.openBoundaryPlaces P.chart) (z : ℤ_[ell]) :=
    let selected := hParameter w
    retainedBoundaryPrimary_of_conjugacy p q Φ₀
      (P.retainedBoundaryParameter ell w (e (Multiplicative.ofAdd z)))
      (Q.retainedBoundaryParameter ell (τ w) (e (Multiplicative.ofAdd (u.val * z))))
      selected.choose (selected.choose_spec z)
  let H₁ := pairLinearCoordinateIso (linearEquivFieldMap (algebraMap E κ) F)
  let H₂ := pairLinearCoordinateIso (linearEquivFieldMap (algebraMap E κ) G)
  have hH₁ : H₁.hom ≫ M.toBase = M.toBase :=
    linearCoordinateIso_hom_comp_π (finCoordinateEquiv (linearEquivFieldMap (algebraMap E κ) F))
  have hH₂ : H₂.hom ≫ M.toBase = M.toBase :=
    linearCoordinateIso_hom_comp_π (finCoordinateEquiv (linearEquivFieldMap (algebraMap E κ) G))
  have hJ₁ : BLκ₁.hom ≫ rationalConfigurationBaseChangeChart L κ AL.labels = P.chart ≫ H₁.hom :=
    (finiteRationalModelBoundaryChart_normalizedScalarExtension k E L κ X.compactificationToBase
      X.openCurve A A' F hFA).trans (congrArg (fun j => j ≫ H₁.hom) hP.symm)
  have hJ₂ : BLκ₂.hom ≫ rationalConfigurationBaseChangeChart L κ BL.labels = Q.chart ≫ H₂.hom :=
    (finiteRationalModelBoundaryChart_normalizedScalarExtension k E L κ Y.compactificationToBase
      Y.openCurve B B' G hGB).trans (congrArg (fun j => j ≫ H₂.hom) hQ.symm)
  let place₁ := coordinateBoundaryPlaceEquiv M P.chart
    (rationalConfigurationBaseChangeChart L κ AL.labels) BLκ₁ H₁ hJ₁
  let place₂ := coordinateBoundaryPlaceEquiv M Q.chart
    (rationalConfigurationBaseChangeChart L κ BL.labels) BLκ₂ H₂ hJ₂
  have hρ₁ (w : M.openBoundaryPlaces P.chart) : place₁ w = ρ₁ w :=
    boundaryPlaceEquiv_reindexed M P.chart j₁ _ BLκ₁ H₁ hP
      (finiteRationalModelBoundaryChart_normalizedScalarExtension k E L κ
        X.compactificationToBase X.openCurve A A' F hFA) hJ₁ w
  have hρ₂ (w : M.openBoundaryPlaces Q.chart) : place₂ w = ρ₂ w :=
    boundaryPlaceEquiv_reindexed M Q.chart j₂ _ BLκ₂ H₂ hQ
      (finiteRationalModelBoundaryChart_normalizedScalarExtension k E L κ
        Y.compactificationToBase Y.openCurve B B' G hGB) hJ₂ w
  have hFiniteMatching (w : M.openBoundaryPlaces P.chart) : ρ₂ (τ w) = τL (ρ₁ w) := by
    have h := normalizedFiniteModelBareMatching_commutes k E L κ X.compactificationToBase
      Y.compactificationToBase X.openCurve Y.openCurve A A' B B' τE σ σ' a b hσ hσ'
      F G hFA hGB hF hG (d₁ w)
    change b₂ (n₂ (d₂ (τ (d₁.symm (d₁ w))))) = τL (b₁ (n₁ (d₁ w))) at h
    rw [d₁.symm_apply_apply] at h
    exact h
  have hτL (w : M.openBoundaryPlaces P.chart) : place₂ (τ w) = τL (place₁ w) :=
    (hρ₂ (τ w)).trans ((hFiniteMatching w).trans (congrArg τL (hρ₁ w).symm))
  let side₁ := @normalized_primaryParameter_of_original k _ _ X Λ₁ Ω₁ _ _ _ _ _ _ x P
  let side₂ := @normalized_primaryParameter_of_original k _ _ Y Λ₂ Ω₂ _ _ _ _ _ _ y Q
  let compare₁ := @side₁ L.toIntermediateField ‹Field.FG L› (inferInstance : Infinite L)
    ‹IsSepClosure L κ› ‹IsAlgClosure L κ› AL.labels
    AL.card_ge_three BLκ₁ AV₁ hV₁ ell ‹Fact ell.Prime›
  let compare₂ := @side₂ L.toIntermediateField ‹Field.FG L› (inferInstance : Infinite L)
    ‹IsSepClosure L κ› ‹IsAlgClosure L κ› BL.labels
    BL.card_ge_three BLκ₂ AV₂ hV₂ ell ‹Fact ell.Prime›
  let hSide₁ := compare₁ hAmbient₁ hCoeff₁ H₁ hH₁ hJ₁ HL ιL hιL S₁ c₁ δ₁ hδ₁ huv₁ hmk₁ e
  let hSide₂ := compare₂ hAmbient₂ hCoeff₂ H₂ hH₂ hJ₂ HL ιL hιL S₂ c₂ δ₂ hδ₂ huv₂ hmk₂ e
  have hNative : RationalConfigurationPrimaryMultiplier L κ AL.labels BL.labels Ω₁ Ω₂ ell
      βL τL e uL := by
    unfold RationalConfigurationPrimaryMultiplier
    dsimp only [βL, uL, pL, qL]
    let transport := rationalConfiguration_transport_selected_primary_scalar L κ AL.labels BL.labels
      AL.card_ge_three BL.card_ge_three Ω₁ Ω₂ ell
      (V₀ := M.openBoundaryPlaces P.chart) (W₀ := M.openBoundaryPlaces Q.chart) p q HL ιL hιL Φ₀
    let atPlaces := transport S₁ S₂ τ τL place₁ place₂ hτL e u v₁ v₂ f₀ g₀
    with_reducible refine atPlaces ?_ ?_ ?_
    · intro w z
      have h := hSide₁ w z
      dsimp only [p, f₀, v₁, place₁] at h ⊢
      delta GenusZeroPeripheralModel.arithmeticPoint
        GenusZeroHyperbolicCurve.metabelianMarking at h
      dsimp only [xGeom, yGeom] at h ⊢
      with_reducible exact h
    · intro w z
      have h := hSide₂ w z
      dsimp only [q, g₀, v₂, place₂] at h ⊢
      delta GenusZeroPeripheralModel.arithmeticPoint
        GenusZeroHyperbolicCurve.metabelianMarking at h
      dsimp only [xGeom, yGeom] at h ⊢
      with_reducible exact h
    · intro w z
      have h := hOld w z
      dsimp only [f₀, g₀]
      with_reducible exact h
  obtain ⟨H, hH, J, hJ, hJchart, hUnit⟩ :=
    exists_normalized_rationalConfiguration_reconstruction L κ AL.labels BL.labels
      AL.card_ge_three BL.card_ge_three Ω₁ Ω₂ σL (tL 0) (tL 1) (tL 2)
      (tL.injective.ne (by decide)) (tL.injective.ne (by decide)) (tL.injective.ne (by decide))
      hzero hinfinity hone hzero' hinfinity' hone' ell r₀ hm hRoots βL e uL hNative
  have hχ₁ : v₁ = cyclotomicCharacter κ ell
      (rationalConfigurationChosenKummerLabel L κ AL.labels Ω₁).toRingEquiv := by
    let : Algebra k Ω₁ := P.baseAlgebra
    let : Algebra κ Ω₁ := P.coefficientAlgebra
    let : IsScalarTower k κ Ω₁ := P.coefficientTower
    exact aligned_constantCover_cyclotomic_eq_chosenKummerLabel k L κ Ω₁ X.toBase
      P.arithmeticPoint P.arithmeticCoefficient P.arithmeticAlignment AL.labels hCoeff₁ ell
  have hχ₂ : v₂ = cyclotomicCharacter κ ell
      (rationalConfigurationChosenKummerLabel L κ BL.labels Ω₂).toRingEquiv := by
    let : Algebra k Ω₂ := Q.baseAlgebra
    let : Algebra κ Ω₂ := Q.coefficientAlgebra
    let : IsScalarTower k κ Ω₂ := Q.coefficientTower
    exact aligned_constantCover_cyclotomic_eq_chosenKummerLabel k L κ Ω₂ Y.toBase
      Q.arithmeticPoint Q.arithmeticCoefficient Q.arithmeticAlignment BL.labels hCoeff₂ ell
  rw [← hχ₂, ← hχ₁] at hUnit
  have hu : u = 1 := by
    calc
      u = v₂ * uL * v₁⁻¹ := by dsimp only [uL]; group
      _ = 1 := hUnit
  have hpro₁ : j₁ ≫ P.properIso.hom ≫ pullback.fst X.compactificationToBase (specMap k κ) =
      pullback.snd (specMap k κ) X.toBase ≫ X.openCurve.ι := by
    rw [← hP]
    exact P.chartProjection
  have hpro₂ : j₂ ≫ Q.properIso.hom ≫ pullback.fst Y.compactificationToBase (specMap k κ) =
      pullback.snd (specMap k κ) Y.toBase ≫ Y.openCurve.ι := by
    rw [← hQ]
    exact Q.chartProjection
  have hbase₁ : j₁ ≫ M.toBase = pullback.fst (specMap k κ) X.toBase := by
    rw [← hP]
    exact P.chartBase
  have hbase₂ : j₂ ≫ M.toBase = pullback.fst (specMap k κ) Y.toBase := by
    rw [← hQ]
    exact Q.chartBase
  obtain ⟨I, hI, _, K, hK, hChart, hPlace, _⟩ :=
    exists_descended_normalizedFiniteModelProjectiveReconstruction
    k E L κ X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve
    A A' B B' P.arithmeticPoint P.properIso Q.properIso P.properBase Q.properBase
    hpro₁ hpro₂ hbase₁ hbase₂ τE σ hσ hGalE σ' a b hσ' F G hFA hGB hF hG H hH J hJ hJchart
  let C := pairLinearCoordinateIso K
  let Iκ := coefficientBaseChangeSchemeIso (specMap k κ) X.toBase Y.toBase I hI
  have hChart₀ : Iκ.hom ≫ Q.chart = P.chart ≫ C.hom := by
    rw [hP, hQ]
    exact hChart
  have hPlace₀ : boundaryPlaceEquivOfModelIso M M P.chart Q.chart C Iκ hChart₀ = τ := by
    rw [boundaryPlaceEquivOfModelIso_changeCharts M M P.chart j₁ Q.chart j₂ hP hQ
      C Iκ hChart₀ hChart, hPlace]
    apply Equiv.ext
    intro v
    change d₂.symm (d₂ (τ (d₁.symm (d₁ v)))) = τ v
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hthree : 3 ≤ Nat.card (M.openBoundaryPlaces Q.chart) := calc
    3 ≤ B.labels.card := B.card_ge_three
    _ = Nat.card B.labels := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card (M.openBoundaryPlaces Q.chart) := Nat.card_congr (l₂.trans d₂.symm)
  refine ⟨I, X.realizes_of_original_boundary_comparison k Y x y P Q I hI ell L BL.labels
    BL.card_ge_three C hK hChart₀ P.boundaryPrimeFamily.val Q.boundaryPrimeFamily.val
    (_hQ₁ := P.boundaryPrimeFamily.property) (_hQ₂ := Q.boundaryPrimeFamily.property) τ hPlace₀
    HL ιL hιL S₂ (Q.center_eq_bot ell hthree) e u hu Φ ?_⟩
  intro v
  let f (z : ℤ_[ell]) := Φ₀.val (P.retainedBoundaryParameter ell v
    (e (Multiplicative.ofAdd z))).val
  let g (z : ℤ_[ell]) := (Q.retainedBoundaryParameter ell (τ v)
    (e (Multiplicative.ofAdd (u.val * z)))).val
  have hConjugacy := exists_conjugacy_equation q f g (hParameter v)
  dsimp only [q, yGeom, f, g, Φ₀] at hConjugacy
  unfold GenusZeroPeripheralModel.retainedBoundaryParameter at hConjugacy
  delta GenusZeroPeripheralModel.arithmeticPoint GenusZeroPeripheralModel.markedPointChange
    at hConjugacy
  dsimp +instances only at hConjugacy ⊢
  with_reducible exact hConjugacy

/-- The prescribed marked metabelian isomorphism admits a realization on
the original genus-zero curves at the originally specified points. -/
theorem exists_genusZeroCurveIso_realizing
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    (X Y : GenusZeroHyperbolicCurve k)
    {Λ₁ Λ₂ : Type} [Field Λ₁] [Field Λ₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
    (x : Spec (.of Λ₁) ⟶ X.toScheme) (y : Spec (.of Λ₂) ⟶ Y.toScheme)
    (ell : ℕ) [Fact ell.Prime]
    (Φ : OverQuotientEquiv πᵐ[ell](X, x).toMonoidHom πᵐ[ell](Y, y).toMonoidHom) :
    ∃ I : X.toScheme ≅ Y.toScheme, X.Realizes Y x y ell I Φ := by
  classical
  let κ := AlgebraicClosure k
  let M := projectiveLineRatFuncModel κ
  obtain ⟨E, A, B, P, Q, hP, hQ, hPeriph⟩ := exists_genusZeroPeripheralCorrespondence k X Y x y ell
  let Φ₀ := ((P.markedPointChange ell).symm.trans Φ).trans (Q.markedPointChange ell)
  let hSelected := P.correspondence_at Q ell Φ₀ hPeriph
  let extract := selectedBoundary_parameters_and_galois k X Y P Q E A B ell Φ₀ hSelected
  obtain ⟨τ, e, u, hGalE, hParameter⟩ := extract hP hQ
  let j₁ := finiteRationalModelBoundaryChart k E κ X.toBase A.labels A.openIso A.openBase
  let j₂ := finiteRationalModelBoundaryChart k E κ Y.toBase B.labels B.openIso B.openBase
  let d₁ := Set.equivOfEq (congrArg M.openBoundaryPlaces hP)
  let d₂ := Set.equivOfEq (congrArg M.openBoundaryPlaces hQ)
  let τE : M.openBoundaryPlaces j₁ ≃ M.openBoundaryPlaces j₂ := d₁.symm.trans (τ.trans d₂)
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let r₀ := cyclicKummerExponent ell
  have hm := three_le_cyclicKummerDegree ell (Fact.out : ell.Prime)
  let : NeZero (ell ^ r₀) := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hm).ne'⟩
  have hR := exists_matchedFiniteModels_normalizedRadicalExtension k κ E (ell ^ r₀)
    X.compactificationToBase Y.compactificationToBase X.openCurve Y.openCurve A B τE
  exact genusZeroCurveIso_of_normalizedModels k X Y x y ell Φ E A B P Q
    hP hQ τ e u hGalE hParameter hR

end AnabelianGeometry.WeightFiltration
