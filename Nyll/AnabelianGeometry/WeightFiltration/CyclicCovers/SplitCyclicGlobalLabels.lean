module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNormalizedCyclicPlaceFiber
public import Nyll.AnabelianGeometry.KummerTheory.NativeCyclicFiberMatchingFromPlace
public import Nyll.AnabelianGeometry.KummerTheory.NamedGeometricCyclicDeckChart
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicBaseLabels
public import Nyll.AnabelianGeometry.KummerTheory.FixedNativeCyclicLabelsFromPlaces

/-! # The global cyclic boundary labels of one marked split comparison -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups
open SchemeTheory EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Cohomology
open AlgebraicCurve.CurveModel.OpenKummer AnabelianGeometry.KummerTheory
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.ProjectiveLine AlgebraicCurve.RationalFunctionField
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Classical.decEq MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower placeBaseAmbientAlgebra placeBaseAmbientTower
  absolutePlaceNormalizationAction proCResidualCore_isClosed
  residualQuotient_totallyDisconnectedSpace

local instance globalCyclicCoverGeometricOpen
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

/-- The common native cyclic-cover statement, with optional global projective labels. -/
abbrev splitCyclicGlobalLabelsStatement (withLabels : Bool)
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (_hs : 3 ≤ s.card) (_ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] (r : ℕ) [HasEnoughRootsOfUnity k (ell ^ r)]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    (u : ℤ_[ell]ˣ)
    (τ : s ≃ t) (a₀ b₀ c₀ : s) (_hab : a₀ ≠ b₀) (_hca : c₀ ≠ a₀) (_hcb : c₀ ≠ b₀)
    (_ha : a₀.val = affinePoint 0) (_hb : b₀.val = infinityPoint) (_hc : c₀.val = affinePoint 1)
    (_ha' : (τ a₀).val = affinePoint 0) (_hb' : (τ b₀).val = infinityPoint)
    (_hc' : (τ c₀).val = affinePoint 1)
    (_hτ : ∀ d : s,
      (rationalConfigurationPrimaryInertia k κ s Ω₁ ell
          (rationalConfigurationBoundaryPlace k κ s d)).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
        rationalConfigurationPrimaryInertia k κ t Ω₂ ell
          (rationalConfigurationBoundaryPlace k κ t (τ d)))
    (S T : Finset (Projectivization k (k × k))) (E₁ E₂ : Finset k)
    (_hInfS : (infinityPoint : Projectivization k (k × k)) ∈ S)
    (_hInfT : (infinityPoint : Projectivization k (k × k)) ∈ T)
    (_hS : ∀ z : k, affinePoint z ∈ S ↔ z ∈ E₁)
    (_hT : ∀ z : k, affinePoint z ∈ T ↔ z ∈ E₂) : Prop :=
    let n : ℕ+ := ⟨ell ^ r, pow_pos (Fact.out : ell.Prime).pos _⟩
    let I := {d : s // d ≠ b₀}
    let f₁ : I → k := fun d => algebraMap k k (crossRatio a₀.val b₀.val c₀.val d.val.val)
    let f₂ : I → k := fun d => algebraMap k k
      (crossRatio (τ a₀).val (τ b₀).val (τ c₀).val (τ d.val).val)
    ∀ (_hmem₁ : ∀ i (z : k), z ^ (ell ^ r) = f₁ i → z ∈ E₁)
      (_hmem₂ : ∀ i (z : k), z ^ (ell ^ r) = f₂ i → z ∈ E₂)
      (_hroots₁ : ∀ z : E₁, ∃ i, z.val ^ (ell ^ r) = f₁ i)
      (_hroots₂ : ∀ z : E₂, ∃ i, z.val ^ (ell ^ r) = f₂ i)
      (r₁ r₂ : I → k) (_ : ∀ i, r₁ i ^ (ell ^ r) = f₁ i)
      (_ : ∀ i, r₂ i ^ (ell ^ r) = f₂ i)
      (w₁ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
      (w₂ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t)) n)
      (_hw₁ : (w₁.val : RatFunc κ) = RatFunc.X) (_hw₂ : (w₂.val : RatFunc κ) = RatFunc.X),
    let A := rootsOfUnity (n : ℕ) κ
    let : TopologicalSpace A := ⊥
    let F₁ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ s Ω₁)
    let F₂ := arithmeticProPMetabelianMk ell (rationalConfigurationArithmeticProjection k κ t Ω₂)
    ∀ (χ₁ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell →ₜ* A)
      (χ₂ : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell →ₜ* A),
      (∀ g, χ₁ (F₁ (rationalConfigurationGeometricInclusion k κ s Ω₁ g)) =
        rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁ g) →
      (∀ g, χ₂ (F₂ (rationalConfigurationGeometricInclusion k κ t Ω₂ g)) =
        rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂ g) →
      (∀ x, χ₂ (Φ x) = χ₁ x ^ ((u : ℤ_[ell]).toZModPow r).val) →
      let U₁ := originalFieldGeometricScheme k κ s
      let U₂ := originalFieldGeometricScheme k κ t
      let M := projectiveLineRatFuncModel κ
      let j₁ : U₁ ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
      let j₂ : U₂ ⟶ M.C := rationalConfigurationBaseChangeChart k κ t
      let hj₁ : DenseRange j₁ := rationalConfigurationBaseChangeChart_denseRange k κ s
      let hj₂ : DenseRange j₂ := rationalConfigurationBaseChangeChart_denseRange k κ t
      let hn : IsUnit ((n : ℕ) : κ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
      let W₁ := M.openKummerCover (M.openBoundaryPlaces j₁) n hn w₁ j₁ hj₁
        (M.place_not_mem_openBoundaryPlaces j₁)
      let W₂ := M.openKummerCover (M.openBoundaryPlaces j₂) n hn w₂ j₂ hj₂
        (M.place_not_mem_openBoundaryPlaces j₂)
      let p₁ := rationalConfigurationBoundaryPlace k κ s
      let p₂ := fun d : s => rationalConfigurationBoundaryPlace k κ t (τ d)
      let c₁ := rationalConfigurationGeometricFieldAlgEquiv k κ s
      let c₂ := rationalConfigurationGeometricFieldAlgEquiv k κ t
      let v₁ := fun d : s => (M.reparametrizeFieldBoundaryEquiv c₁ j₁ (p₁ d)).val
      let v₂ := fun d : s => (M.reparametrizeFieldBoundaryEquiv c₂ j₂ (p₂ d)).val
      let : IsCurveOver κ U₁.functionField := rationalConfigurationFunctionField_isCurveOver k κ s
      let : IsCurveOver κ U₂.functionField := rationalConfigurationFunctionField_isCurveOver k κ t
      let : CharZero U₁.functionField :=
        Algebra.charZero_of_charZero (R := κ) (A := U₁.functionField)
      let : CharZero U₂.functionField :=
        Algebra.charZero_of_charZero (R := κ) (A := U₂.functionField)
      let : IsSepClosure U₁.functionField Ω₁ := inferInstance
      let : IsSepClosure U₂.functionField Ω₂ := inferInstance
      let Γ₁ := rationalConfigurationGeometricGroup k κ s Ω₁
      let Γ₂ := rationalConfigurationGeometricGroup k κ t Ω₂
      let m₁ := (proPMetabelianMk ell Γ₁).toMonoidHom
      let m₂ := (proPMetabelianMk ell Γ₂).toMonoidHom
      let e := (rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMulEquiv
      let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
      let a := finitePadicUnitPowerEquiv ell r A
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity κ (n : ℕ)) u
      ∀ (x₁ : (fiber (U₁.genericExtensionMorphism Ω₁)).obj W₁)
        (x₂ : (fiber (U₂.genericExtensionMorphism Ω₂)).obj W₂)
        (hW₁ : IsGalois W₁) (hW₂ : IsGalois W₂),
        let : IsGalois W₁ := hW₁
        let : IsGalois W₂ := hW₂
        let : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
        let : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
        let F₁ := U₁.functionField
        let F₂ := U₂.functionField
        let L₁ := W₁.left.functionField
        let L₂ := W₂.left.functionField
        let : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra W₁
        let : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra W₂
        let : Algebra κ L₁ := ((algebraMap F₁ L₁).comp (algebraMap κ F₁)).toAlgebra
        let : Algebra κ L₂ := ((algebraMap F₂ L₂).comp (algebraMap κ F₂)).toAlgebra
        let : IsScalarTower κ F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
        let : IsScalarTower κ F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
        let : FiniteDimensional F₁ L₁ :=
          finiteDimensional_functionField_of_finiteEtale_isConnected W₁
        let : FiniteDimensional F₂ L₂ :=
          finiteDimensional_functionField_of_finiteEtale_isConnected W₂
        let : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale W₁ hW₁
        let : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale W₂ hW₂
        let χG₁ : Γ₁ → A := rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁
        let χG₂ : Γ₂ → A := rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂
        let v := ((u : ℤ_[ell]).toZModPow r).val
        ∀ (C₁ : RatFunc κ ≃ₐ[κ] L₁) (C₂ : RatFunc κ ≃ₐ[κ] L₂),
          NativeCyclicPowerChart n c₁ C₁ →
          NativeCyclicPowerChart n c₂ C₂ →
          NativeCyclicDeckRootCharacter n W₁ hW₁ (U₁.genericExtensionMorphism Ω₁) x₁ χG₁ C₁ →
          NativeCyclicDeckRootCharacter n W₂ hW₂ (U₂.genericExtensionMorphism Ω₂) x₂ χG₂ C₂ →
          let NativeFiber (d : s) :=
            CyclicNativeFiberMatching (ell ^ r) v (C₁ RatFunc.X) (C₂ RatFunc.X) (v₁ d) (v₂ d)
          let Track (d : s) (N : NativeFiber d) : Prop :=
            let V₁ := v₁ d
            let V₂ := v₂ d
            let : Algebra V₁.toValuationSubring Ω₁ := placeBaseAmbientAlgebra (Ω := Ω₁) V₁
            let : Algebra V₂.toValuationSubring Ω₂ := placeBaseAmbientAlgebra (Ω := Ω₂) V₂
            let : IsScalarTower V₁.toValuationSubring F₁ Ω₁ :=
              placeBaseAmbientTower (Ω := Ω₁) V₁
            let : IsScalarTower V₂.toValuationSubring F₂ Ω₂ :=
              placeBaseAmbientTower (Ω := Ω₂) V₂
            ∃ (Q₁ : Ideal (integralClosure V₁.toValuationSubring Ω₁))
            (Q₂ : Ideal (integralClosure V₂.toValuationSubring Ω₂)),
            Q₁.IsMaximal ∧ Q₂.IsMaximal ∧
            (Q₁.inertia Gal(Ω₁/U₁.functionField)).map
              (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁) =
                rationalConfigurationChosenInertia k κ s Ω₁ (p₁ d) ∧
            (Q₂.inertia Gal(Ω₂/U₂.functionField)).map
              (absoluteGenericGaloisToFundamentalGroup U₂ Ω₂) =
                rationalConfigurationChosenInertia k κ t Ω₂ (p₂ d) ∧
            ∃ g : MaxSolvQuot (rationalConfigurationProPGroup k κ t Ω₂ ell) 2,
              ((rationalConfigurationMetabelianInertia k κ s Ω₁ ell (p₁ d)).map
                e.toMonoidHom).map (MulAut.conj g).toMonoidHom =
                  rationalConfigurationMetabelianInertia k κ t Ω₂ ell (p₂ d) ∧
              MarkedPointedCoverPlaceFiberWithFixedMatching Ω₁ Ω₂ W₁ W₂ A x₁ x₂ m₁ m₂
                χG₁ χG₂ e a V₁ V₂ Q₁ Q₂ g N.placeMatching
          if withLabels then
            ∃ (labels : FixedNativeCyclicLabels k k s t τ a₀ b₀ c₀ ell r u S T E₁ E₂)
              (N : ∀ d, NativeFiber d), (∀ d, Track d (N d)) ∧
              (∀ (i : I) (z : E₁), z.val ^ (ell ^ r) = f₁ i →
                ∀ w : Place.galoisPlaceFiber (L := L₁) (v₁ i.val),
                  w.val = Place.congrEquiv C₁.toRingEquiv C₁.commutes
                    (placeOfPoint κ (algebraMap k κ z.val)) →
                  ((N i.val).placeMatching w).val = Place.congrEquiv C₂.toRingEquiv C₂.commutes
                    (placeOfPoint κ (algebraMap k κ (labels.matching z).val))) ∧
              ∀ w : Place.galoisPlaceFiber (L := L₁) (v₁ b₀),
                w.val = Place.congrEquiv C₁.toRingEquiv C₁.commutes (placeInfty κ) ∧
                ((N b₀).placeMatching w).val =
                  Place.congrEquiv C₂.toRingEquiv C₂.commutes (placeInfty κ)
          else ∃ (N : ∀ d, NativeFiber d), ∀ d, Track d (N d)

private theorem exists_splitCyclicGlobalLabelsCore
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] (r : ℕ) [HasEnoughRootsOfUnity k (ell ^ r)]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    (u : ℤ_[ell]ˣ)
    (τ : s ≃ t) (a₀ b₀ c₀ : s) (hab : a₀ ≠ b₀) (hca : c₀ ≠ a₀) (hcb : c₀ ≠ b₀)
    (ha : a₀.val = affinePoint 0) (hb : b₀.val = infinityPoint) (hc : c₀.val = affinePoint 1)
    (ha' : (τ a₀).val = affinePoint 0) (hb' : (τ b₀).val = infinityPoint)
    (hc' : (τ c₀).val = affinePoint 1)
    (hτ : ∀ d : s,
      (rationalConfigurationPrimaryInertia k κ s Ω₁ ell
          (rationalConfigurationBoundaryPlace k κ s d)).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
        rationalConfigurationPrimaryInertia k κ t Ω₂ ell
          (rationalConfigurationBoundaryPlace k κ t (τ d)))
    (S T : Finset (Projectivization k (k × k))) (E₁ E₂ : Finset k)
    (hInfS : (infinityPoint : Projectivization k (k × k)) ∈ S)
    (hInfT : (infinityPoint : Projectivization k (k × k)) ∈ T)
    (hS : ∀ z : k, affinePoint z ∈ S ↔ z ∈ E₁)
    (hT : ∀ z : k, affinePoint z ∈ T ↔ z ∈ E₂) :
    splitCyclicGlobalLabelsStatement false k κ s t hs ht Ω₁ Ω₂ ell r Φ hΦ u τ a₀ b₀ c₀
      hab hca hcb ha hb hc ha' hb' hc' hτ S T E₁ E₂ hInfS hInfT hS hT := by
  unfold splitCyclicGlobalLabelsStatement
  intro n I f₁ f₂ hmem₁ hmem₂ hroots₁ hroots₂ r₁ r₂ hr₁ hr₂ w₁ w₂ hw₁ hw₂
    A top F₁ F₂ χ₁ χ₂ hχ₁ hχ₂ hχ U₁ U₂ M j₁ j₂ hj₁ hj₂ hn W₁ W₂ p₁ p₂ c₁ c₂ v₁ v₂
    curve₁ curve₂ char₁ char₂ sep₁ sep₂ Γ₁ Γ₂ m₁ m₂ e nz a x₁ x₂ hW₁ hW₂
    gal₁ gal₂ int₁ int₂ K₁ K₂ L₁ L₂ alg₁ alg₂ const₁ const₂ tower₁ tower₂ fin₁ fin₂
    fldGal₁ fldGal₂ χG₁ χG₂ v C₁ C₂ hC₁ hC₂ hRoot₁ hRoot₂ NativeFiber Track
  unfold NativeCyclicDeckRootCharacter at hRoot₁ hRoot₂
  have hFiber (d : s) : ∃ M : NativeFiber d, Track d M := by
    let V₁ := v₁ d
    let V₂ := v₂ d
    let : Algebra V₁.toValuationSubring Ω₁ := placeBaseAmbientAlgebra (Ω := Ω₁) V₁
    let : Algebra V₂.toValuationSubring Ω₂ := placeBaseAmbientAlgebra (Ω := Ω₂) V₂
    let : IsScalarTower V₁.toValuationSubring K₁ Ω₁ := placeBaseAmbientTower (Ω := Ω₁) V₁
    let : IsScalarTower V₂.toValuationSubring K₂ Ω₂ := placeBaseAmbientTower (Ω := Ω₂) V₂
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hI₁, hI₂, g, hg, hTransport⟩ :=
      splitNormalizedCyclicPlaceFiber_transport
        k κ s t hs ht Ω₁ Ω₂ ell r n rfl Φ hΦ u w₁ w₂ hw₁ hw₂ (p₁ d) (p₂ d) (hτ d)
          χ₁ χ₂ hχ₁ hχ₂ hχ x₁ x₂
    obtain ⟨M, hM⟩ := exists_nativeCyclicFiberMatching_with_fixed_place (n : ℕ)
      hTransport hW₁ hW₂ v (fun _ => rfl) C₁ C₂ hRoot₁ hRoot₂
    refine ⟨M, Q₁, Q₂, hQ₁, hQ₂, hI₁, hI₂, g, hg, ?_⟩
    exact hM
  exact Classical.skolem.mp hFiber

private theorem cyclicCoverPlaceFiber_eq_infty
    {κ F L : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field L]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    [FiniteDimensional F L] [_root_.IsGalois F L]
    (c : RatFunc κ ≃ₐ[κ] F) (C : RatFunc κ ≃ₐ[κ] L) (n : ℕ+)
    (hC : ∀ z, C.symm (algebraMap F L (c z)) = ratFuncPowerHom κ n n.pos z)
    (v : Place κ F) (hv : v = Place.congrEquiv c.toRingEquiv c.commutes (placeInfty κ))
    (w : Place.galoisPlaceFiber (L := L) v) :
    w.val = Place.congrEquiv C.toRingEquiv C.commutes (placeInfty κ) :=
  (cyclicCoverPlaceFiber_infty_iff c C n w.val hC).mp (w.property.trans hv)

/-- Starting with the same marked base comparison, fix the native place
correspondence at every original cusp. Assemble its finite data into the
Kummer labels and retain the very same normalizations, including infinity. -/
theorem exists_splitCyclicGlobalLabels
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] (r : ℕ) [HasEnoughRootsOfUnity k (ell ^ r)]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    (u : ℤ_[ell]ˣ)
    (τ : s ≃ t) (a₀ b₀ c₀ : s) (hab : a₀ ≠ b₀) (hca : c₀ ≠ a₀) (hcb : c₀ ≠ b₀)
    (ha : a₀.val = affinePoint 0) (hb : b₀.val = infinityPoint) (hc : c₀.val = affinePoint 1)
    (ha' : (τ a₀).val = affinePoint 0) (hb' : (τ b₀).val = infinityPoint)
    (hc' : (τ c₀).val = affinePoint 1)
    (hτ : ∀ d : s,
      (rationalConfigurationPrimaryInertia k κ s Ω₁ ell
          (rationalConfigurationBoundaryPlace k κ s d)).map
        (rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ).toMonoidHom =
        rationalConfigurationPrimaryInertia k κ t Ω₂ ell
          (rationalConfigurationBoundaryPlace k κ t (τ d)))
    (S T : Finset (Projectivization k (k × k))) (E₁ E₂ : Finset k)
    (hInfS : (infinityPoint : Projectivization k (k × k)) ∈ S)
    (hInfT : (infinityPoint : Projectivization k (k × k)) ∈ T)
    (hS : ∀ z : k, affinePoint z ∈ S ↔ z ∈ E₁)
    (hT : ∀ z : k, affinePoint z ∈ T ↔ z ∈ E₂) :
    splitCyclicGlobalLabelsStatement true k κ s t hs ht Ω₁ Ω₂ ell r Φ hΦ u τ a₀ b₀ c₀
      hab hca hcb ha hb hc ha' hb' hc' hτ S T E₁ E₂ hInfS hInfT hS hT := by
  unfold splitCyclicGlobalLabelsStatement
  intro n I f₁ f₂ hmem₁ hmem₂ hroots₁ hroots₂ r₁ r₂ hr₁ hr₂ w₁ w₂ hw₁ hw₂
    A top F₁ F₂ χ₁ χ₂ hχ₁ hχ₂ hχ U₁ U₂ M j₁ j₂ hj₁ hj₂ hn W₁ W₂ p₁ p₂ c₁ c₂ v₁ v₂
    curve₁ curve₂ char₁ char₂ sep₁ sep₂ Γ₁ Γ₂ m₁ m₂ e nz a x₁ x₂ hW₁ hW₂
    gal₁ gal₂ int₁ int₂ K₁ K₂ L₁ L₂ alg₁ alg₂ const₁ const₂ tower₁ tower₂ fin₁ fin₂
    fldGal₁ fldGal₂ χG₁ χG₂ v C₁ C₂ hC₁ hC₂ hRoot₁ hRoot₂ NativeFiber Track
  let matchBase := exists_splitCyclicGlobalLabelsCore k κ s t hs ht Ω₁ Ω₂ ell r Φ hΦ u
  let atCusps := matchBase τ a₀ b₀ c₀ hab hca hcb ha hb hc ha' hb' hc' hτ
  let onCovers := atCusps S T E₁ E₂ hInfS hInfT hS hT
  let withRoots := onCovers hmem₁ hmem₂ hroots₁ hroots₂ r₁ r₂ hr₁ hr₂
  let withUnits := withRoots w₁ w₂ hw₁ hw₂
  let withCharacters := withUnits χ₁ χ₂ hχ₁ hχ₂ hχ
  let withPoints := withCharacters x₁ x₂ hW₁ hW₂
  let withCharts := withPoints C₁ C₂ hC₁ hC₂
  let withSourceDeck := withCharts hRoot₁
  let selected := withSourceDeck hRoot₂
  let N := selected.choose
  have hTracks := selected.choose_spec
  have hBase₁ (i : I) : v₁ i.val = Place.congrEquiv c₁.toRingEquiv c₁.commutes
      (placeOfPoint κ (algebraMap k κ (f₁ i))) := by
    exact rationalConfiguration_reparametrizedBoundaryPlace_of_affineLabel k k κ s i.val _
      (rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio s a₀ b₀ c₀
        ha hb hc i.val i.property)
  have hBase₂ (i : I) : v₂ i.val = Place.congrEquiv c₂.toRingEquiv c₂.commutes
      (placeOfPoint κ (algebraMap k κ (f₂ i))) := by
    exact rationalConfiguration_reparametrizedBoundaryPlace_of_affineLabel k k κ t (τ i.val) _
      (rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio t (τ a₀) (τ b₀) (τ c₀)
        ha' hb' hc' (τ i.val) (τ.injective.ne i.property))
  let finiteLabels := exists_fixedNativeCyclicLabels_of_placeFamily
    k k κ (F₁ := K₁) (F₂ := K₂) (G₁ := L₁) (G₂ := L₂) s t τ a₀ b₀ c₀ hab hca hcb ell r u
  let inCharts := finiteLabels c₁ c₂ C₁ C₂
  let atBoundary := inCharts S T E₁ E₂ hInfS hInfT hS hT v₁ v₂
  let withPowers := atBoundary hBase₁ hBase₂ hC₁ hC₂
  let withLabels := withPowers hmem₁ hmem₂ hroots₁ hroots₂ r₁ r₂ hr₁ hr₂
  obtain ⟨labels, hPlace⟩ := withLabels N
  refine ⟨labels, N, hTracks, hPlace, ?_⟩
  intro w
  have hInf₁ : v₁ b₀ = Place.congrEquiv c₁.toRingEquiv c₁.commutes (placeInfty κ) := by
    change Place.congrEquiv c₁.toRingEquiv c₁.commutes
      (rationalConfigurationBoundaryPlace k κ s b₀).val = _
    rw [rationalConfiguration_boundaryPlace_of_infinityLabel k κ s b₀ hb]
  have hInf₂ : v₂ b₀ = Place.congrEquiv c₂.toRingEquiv c₂.commutes (placeInfty κ) := by
    change Place.congrEquiv c₂.toRingEquiv c₂.commutes
      (rationalConfigurationBoundaryPlace k κ t (τ b₀)).val = _
    rw [rationalConfiguration_boundaryPlace_of_infinityLabel k κ t (τ b₀) hb']
  let infty₁ := cyclicCoverPlaceFiber_eq_infty c₁ C₁ n hC₁ (v₁ b₀) hInf₁
  let infty₂ := cyclicCoverPlaceFiber_eq_infty c₂ C₂ n hC₂ (v₂ b₀) hInf₂
  exact ⟨infty₁ w, infty₂ ((N b₀).placeMatching w)⟩

end AnabelianGeometry.WeightFiltration
