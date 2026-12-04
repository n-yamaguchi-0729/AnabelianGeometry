module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AlignedCurveMetabelianOuterRealization
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralModel
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedMetabelianCuspData
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianBoundaryPrimaryConjugacy

/-! # Realization on the original pointed curves -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.CuspidalInertia
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  markedCuspSourceSMulRatFunc proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactNormalizedRealizationKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k : Type) [Field k] [CharZero k] [Field.FG k]

local notation "κ" => AlgebraicClosure k

private theorem reverse_conjugation {G : Type*} [Group G] (a b c : G)
    (h : a * b * a⁻¹ = c) : b = a⁻¹ * c * a := by
  rw [← h]
  group

/-- A descended curve isomorphism realizes the original marked isomorphism
when its place matching is the prescribed one and the original common
inertia unit is one. A single split finite model supplies the final rigidity. -/
theorem GenusZeroHyperbolicCurve.realizes_of_original_boundary_comparison
    (X Y : GenusZeroHyperbolicCurve k)
    {Ξ Ζ Ω Λ : Type}
    [Field Ξ] [Field Ζ] [Field Ω] [Field Λ] [IsSepClosed Ξ] [IsSepClosed Ζ]
    [IsAlgClosed Ω] [IsAlgClosed Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    [Algebra X.toScheme.functionField Ω] [Algebra Y.toScheme.functionField Λ]
    (x : Spec (.of Ξ) ⟶ X.toScheme) (y : Spec (.of Ζ) ⟶ Y.toScheme)
    (P : GenusZeroPeripheralModel X x Ω) (Q : GenusZeroPeripheralModel Y y Λ)
    (I : X.toScheme ≅ Y.toScheme) (hI : I.hom ≫ Y.toBase = X.toBase)
    (ell : ℕ) [Fact ell.Prime]
    (E : Type) [Field E] [CharZero E] [Field.FG E] [Algebra E κ] [IsAlgClosure E κ]
    (t : Finset (Projectivization E (E × E))) (ht : 3 ≤ t.card)
    [Algebra (originalFieldGeometricScheme E κ t).functionField Λ]
    [IsAlgClosure (originalFieldGeometricScheme E κ t).functionField Λ] :
    let M := projectiveLineRatFuncModel κ
    let U := X.geometricScheme
    let V := Y.geometricScheme
    let j : U ⟶ M.C := P.chart
    let l : V ⟶ M.C := Q.chart
    let : IsOpenImmersion j := P.isOpen
    let : IsOpenImmersion l := Q.isOpen
    let : CompactSpace U := P.isCompact
    let : CompactSpace V := Q.isCompact
    let : Algebra U.functionField Ω := P.functionAlgebra
    let : Algebra V.functionField Λ := Q.functionAlgebra
    let : IsAlgClosure U.functionField Ω := P.functionClosure
    let : IsAlgClosure V.functionField Λ := Q.functionClosure
    let : Algebra κ Ω := P.coefficientAlgebra
    let : Algebra κ Λ := Q.coefficientAlgebra
    let : Algebra k Ω := P.baseAlgebra
    let : Algebra k Λ := Q.baseAlgebra
    let : IsScalarTower k κ Ω := P.coefficientTower
    let : IsScalarTower k κ Λ := Q.coefficientTower
    let ej := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
    let el := M.ffEquiv.trans l.functionFieldRingEquivOfIsOpenImmersion
    let : Algebra (RatFunc κ) U.functionField := ej.toRingHom.toAlgebra
    let : Algebra (RatFunc κ) V.functionField := el.toRingHom.toAlgebra
    let : CharZero U.functionField :=
      Algebra.charZero_of_charZero (R := RatFunc κ) (A := U.functionField)
    let : CharZero V.functionField :=
      Algebra.charZero_of_charZero (R := RatFunc κ) (A := V.functionField)
    let : Algebra (RatFunc κ) Ω := ((algebraMap U.functionField Ω).comp ej.toRingHom).toAlgebra
    let : Algebra (RatFunc κ) Λ := ((algebraMap V.functionField Λ).comp el.toRingHom).toAlgebra
    let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower (RatFunc κ) V.functionField Λ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure (RatFunc κ) Ω := modelFieldChart_isAlgClosure ej
    let : IsAlgClosure (RatFunc κ) Λ := modelFieldChart_isAlgClosure el
    let : IsSepClosure (RatFunc κ) Ω := inferInstance
    let : IsSepClosure (RatFunc κ) Λ := inferInstance
    let : IsSepClosure U.functionField Ω := inferInstance
    let : IsSepClosure V.functionField Λ := inferInstance
    let hj := j.denseRange_of_isOpenImmersion
    let hl := l.denseRange_of_isOpenImmersion
    let hf : algebraMap (RatFunc κ) U.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom := rfl
    let hg : algebraMap (RatFunc κ) V.functionField =
      (l.functionFieldMap hl).comp M.ffEquiv.toRingHom := rfl
    let : IsScalarTower κ (RatFunc κ) Ω :=
      modelFieldChart_coefficient_scalarTower M j hj hf _ P.chartBase P.geometricCoefficient
    let : IsScalarTower κ (RatFunc κ) Λ :=
      modelFieldChart_coefficient_scalarTower M l hl hg _ Q.chartBase Q.geometricCoefficient
    let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
    let : ∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω :=
      fun v => ((algebraMap (RatFunc κ) Ω).comp
        (algebraMap v.val.toValuationSubring (RatFunc κ))).toAlgebra
    let : ∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring (RatFunc κ) Ω :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let : ∀ v : M.openBoundaryPlaces j, IsScalarTower κ v.val.toValuationSubring Ω :=
      fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring (RatFunc κ) Ω
    let : ∀ w : M.openBoundaryPlaces l, Algebra w.val.toValuationSubring Λ :=
      fun w => ((algebraMap (RatFunc κ) Λ).comp
        (algebraMap w.val.toValuationSubring (RatFunc κ))).toAlgebra
    let : ∀ w : M.openBoundaryPlaces l, IsScalarTower w.val.toValuationSubring (RatFunc κ) Λ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let : ∀ w : M.openBoundaryPlaces l, IsScalarTower κ w.val.toValuationSubring Λ :=
      fun w => IsScalarTower.to₁₂₄ κ w.val.toValuationSubring (RatFunc κ) Λ
    let : Finite (M.openBoundaryPlaces j) := M.openBoundaryPlaces_finite j
    let : Finite (M.openBoundaryPlaces l) := M.openBoundaryPlaces_finite l
    let A := Spec.algebraMap k κ
    let J := coefficientBaseChangeSchemeIso A X.toBase Y.toBase I hI
    let xg := U.genericExtensionMorphism Ω
    let yg := V.genericExtensionMorphism Λ
    let x₀ := xg ≫ pullback.snd A X.toBase
    let y₀ := yg ≫ pullback.snd A Y.toBase
    let q := arithmeticFundamentalGroupHom k κ X.toBase x
    let r := arithmeticFundamentalGroupHom k κ Y.toBase y
    let q₀ := arithmeticFundamentalGroupHom k κ X.toBase x₀
    let r₀ := arithmeticFundamentalGroupHom k κ Y.toBase y₀
    let _p₀ := arithmeticProPMetabelianProjection ell q₀
    let s₀ := arithmeticProPMetabelianProjection ell r₀
    let eX : OverQuotientEquiv q.toMonoidHom q₀.toMonoidHom :=
      ⟨continuousConjAut P.pointPath, P.pointPath_marked⟩
    let eY : OverQuotientEquiv r.toMonoidHom r₀.toMonoidHom :=
      ⟨continuousConjAut Q.pointPath, Q.pointPath_marked⟩
    let EX := eX.proPMetabelian ell q q₀
    let EY := eY.proPMetabelian ell r r₀
    let G₁ := geometricProPMetabelianKernelEquiv k κ X.toScheme X.toBase xg ell
    let G₂ := geometricProPMetabelianKernelEquiv k κ Y.toScheme Y.toBase yg ell
    let b := (rationalConfigurationRetainedProjection E κ t Λ ell).toMonoidHom
    let R := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    ∀ (C : M.C ≅ M.C) (_hC : C.hom ≫ M.toBase = M.toBase)
      (hChart : J.hom ≫ l = j ≫ C.hom)
      (Q₁ : ∀ v : M.openBoundaryPlaces j,
        Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
      (Q₂ : ∀ w : M.openBoundaryPlaces l,
        Ideal (normalizationCommAlgCat w.val.toValuationSubring Λ))
      [_hQ₁ : ∀ v, (Q₁ v).IsMaximal] [_hQ₂ : ∀ w, (Q₂ w).IsMaximal],
      ∀ (τ : M.openBoundaryPlaces j ≃ M.openBoundaryPlaces l),
      boundaryPlaceEquivOfModelIso M M j l C J hChart = τ →
      let f₀ := fun v z => (G₁ ((curveMetabelianBoundaryParameter M j hj hf Q₁ ell v).val z)).val
      let g₀ := fun w z => (G₂ ((curveMetabelianBoundaryParameter M l hl hg Q₂ ell w).val z)).val
      ∀ (H : Subgroup Gal(κ/k)) (i : Gal(κ/E) →* Gal(κ/k)) (_hi : Function.Injective i)
        (_T : MarkedModelPreimage s₀ b H i)
        (_hcenter : Subgroup.center s₀.toMonoidHom.ker = ⊥)
        (e : Multiplicative ℤ_[ell] ≃ₜ* R) (u : ℤ_[ell]ˣ) (_hu : u = 1)
        (Φ : OverQuotientEquiv (X.metabelianMarking x ell).toMonoidHom
          (Y.metabelianMarking y ell).toMonoidHom),
      let Φ₀ := (EX.symm.trans Φ).trans EY
      (∀ v, ∃ d, s₀ d = 1 ∧ ∀ z : ℤ_[ell],
        d * Φ₀.val (f₀ v (e (Multiplicative.ofAdd z))) * d⁻¹ =
          g₀ (τ v) (e (Multiplicative.ofAdd (u.val * z)))) →
      X.Realizes Y x y ell I Φ := by
  intro M U V j l oj ol cu cv aU aV clU clV akO akL aKO aKL tKO tKL
    ej el aF₁ aF₂ czU czV aΩ aΛ towerU towerV clF₁ clF₂ sepF₁ sepF₂ sepU sepV hj hl hf hg
    tO tL curveR aRO tRO tKRO aRL tRL tKRL finiteJ finiteL A J xg yg x₀ y₀
    q r q₀ r₀ p₀ s₀ eX eY EX EY G₁ G₂ b R C hC hChart Q₁ Q₂ hQ₁ hQ₂ τ hτ
    f₀ g₀ H i hi T hcenter e u hu Φ Φ₀ h
  subst τ
  let τ := boundaryPlaceEquivOfModelIso M M j l C J hChart
  have hInverse (v : M.openBoundaryPlaces j) : ∃ d, s₀ d = 1 ∧ ∀ z : ℤ_[ell],
      Φ₀.val (f₀ v (e (Multiplicative.ofAdd z))) =
        d * g₀ (τ v) (e (Multiplicative.ofAdd (u.val * z))) * d⁻¹ := by
    obtain ⟨d, hd, hz⟩ := h v
    exact ⟨d⁻¹, by rw [map_inv, hd, inv_one], fun z => by
      rw [inv_inv]
      exact reverse_conjugation d _ _ (hz z)⟩
  have hp := curveMarkedPrimary_boundary_of_retained_conjugate_parameters
    M M j l hj hl hf hg Q₁ Q₂ p₀.toMonoidHom s₀.toMonoidHom Φ₀.val Φ₀.property ell τ
    u hu G₁ G₂ e.toMulEquiv.toEquiv hInverse
  let : Algebra.EssFiniteType (Polynomial κ) (RatFunc κ) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc κ) (nonZeroDivisors (Polynomial κ))
  let : Algebra.EssFiniteType κ (RatFunc κ) :=
    Algebra.EssFiniteType.comp κ (Polynomial κ) (RatFunc κ)
  let : Module.IsTorsionFree U.functionField Ω := DivisionSemiring.to_moduleIsTorsionFree
  let : Module.IsTorsionFree V.functionField Λ := DivisionSemiring.to_moduleIsTorsionFree
  refine ⟨hI, ?_⟩
  exact proPMetabelianOuterOfSchemeIso_eq_of_aligned_boundary_parameters k ‹Field.FG k›
    X.toBase Y.toBase I hI x y M M (genusFF_ratFunc_eq_zero_of_isAlgClosed κ) ell
    j l hj hl hf hg Q₁ Q₂ C hC hChart P.arithmeticCoefficient Q.arithmeticCoefficient
    P.arithmeticAlignment Q.arithmeticAlignment P.pointPath Q.pointPath
    P.pointPath_marked Q.pointPath_marked E t ht Λ H i hi hcenter T Φ hp

end AnabelianGeometry.WeightFiltration
