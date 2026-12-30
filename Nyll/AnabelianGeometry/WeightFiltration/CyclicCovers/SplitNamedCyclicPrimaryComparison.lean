module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFRatFuncEqZeroAlgClosed
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaEmbedding
public import Nyll.AnabelianGeometry.WeightFiltration.KummerCohomologyCharacters
public import Nyll.AnabelianGeometry.WeightFiltration.NamedKummerPrimaryCharacter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.SplitPrimaryCharacterLift

/-!
# Primary comparison of the original split cyclic characters

The actual arithmetic characters restrict to the named geometric monodromy
characters. Their common inertia unit and the original function orders at
corresponding places then determine their transport on the whole primary
geometric abelianization.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups.Cohomology AlgebraicCurve.CurveModel.OpenKummer
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance splitPrimaryCharacterAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

local instance splitPrimaryCharacterChart
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

/-- The original named geometric character at the specified original generic point. -/
def rationalConfigurationNamedKummerCharacter
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [Infinite k]
    [CharZero κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    (n : ℕ+)
    (w : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n) :
    let : TopologicalSpace (rootsOfUnity (n : ℕ) κ) := ⊥
    rationalConfigurationGeometricGroup k κ s Ω →ₜ* rootsOfUnity (n : ℕ) κ :=
  let M := projectiveLineRatFuncModel κ
  let j := rationalConfigurationBaseChangeChart k κ s
  kummerMonodromyCharacter M (M.openBoundaryPlaces j) n w j
    (rationalConfigurationBaseChangeChart_denseRange k κ s)
    (M.place_not_mem_openBoundaryPlaces j)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero))
    ((originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω)

private theorem namedKummerMonodromy_eq_abelianCohomology
    {K F : Type} [Field K] [IsSepClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) (n : ℕ+) (hn : IsUnit ((n : ℕ) : K))
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (w : Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ X)
    (g : Aut (fiber η)) :
    let : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
    let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let y := kummerEtaleClass M (M.openBoundaryPlaces j) n w j hj
      (M.place_not_mem_openBoundaryPlaces j) hn η
    h1AbelianCharacter A η y (TopologicalAbelianization.mk _ g) =
      kummerMonodromyCharacter M (M.openBoundaryPlaces j) n w j hj
        (M.place_not_mem_openBoundaryPlaces j) hn η g := by
  intro top A y
  exact (h1AbelianCharacter_apply_mk A η y g).trans
    (congrArg (fun χ => χ g) (h1Character_openKummer M n hn (M.openBoundaryPlaces j)
      w j hj (M.place_not_mem_openBoundaryPlaces j) η))

/-- The fields, coefficient characters and common boundary unit give the
precise finite character transport on the actual geometric primary groups. -/
theorem splitNamedKummer_markedPrimaryCharacter_transport
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] (r : ℕ) (n : ℕ+) (hnp : (n : ℕ) = ell ^ r)
    (w₁ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (w₂ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t)) n)
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ)
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t))
    (hord : ∀ v, (τ v).val.ord (w₂.val : RatFunc κ) = v.val.ord (w₁.val : RatFunc κ))
    (e : Multiplicative ℤ_[ell] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[ell]) :
    let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    let : TopologicalSpace (rootsOfUnity (n : ℕ) κ) := ⊥
    let : DiscreteTopology (rootsOfUnity (n : ℕ) κ) := ⟨rfl⟩
    let q₁ := rationalConfigurationArithmeticProjection k κ s Ω₁
    let q₂ := rationalConfigurationArithmeticProjection k κ t Ω₂
    (∀ v (a : ℤ_[ell]),
        α (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v
          (e (Multiplicative.ofAdd a))) =
        rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell (τ v)
          (e (Multiplicative.ofAdd (u * a)))) →
    ∀ (χ₁ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell →ₜ*
          rootsOfUnity (n : ℕ) κ)
      (χ₂ : rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell →ₜ*
          rootsOfUnity (n : ℕ) κ),
      (∀ g, χ₁ (arithmeticProPMetabelianMk ell q₁
          (rationalConfigurationGeometricInclusion k κ s Ω₁ g)) =
        rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁ g) →
      (∀ g, χ₂ (arithmeticProPMetabelianMk ell q₂
          (rationalConfigurationGeometricInclusion k κ t Ω₂ g)) =
        rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂ g) →
      ∀ z, rationalConfigurationRetainedCharacterOnPrimary k κ t Ω₂ ell χ₂ (α z) =
        (rationalConfigurationRetainedCharacterOnPrimary k κ s Ω₁ ell χ₁ z) ^
          (u.toZModPow r).val := by
  intro α top disc q₁ q₂ hu χ₁ χ₂ hχ₁ hχ₂ z
  let U₁ := originalFieldGeometricScheme k κ s
  let U₂ := originalFieldGeometricScheme k κ t
  let M := projectiveLineRatFuncModel κ
  let j₁ : U₁ ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let j₂ : U₂ ⟶ M.C := rationalConfigurationBaseChangeChart k κ t
  let : IsOpenImmersion j₁ := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : IsOpenImmersion j₂ := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ t))
  let : CharZero U₁.functionField :=
    Algebra.charZero_of_charZero (R := κ) (A := U₁.functionField)
  let : CharZero U₂.functionField :=
    Algebra.charZero_of_charZero (R := κ) (A := U₂.functionField)
  let : IsSepClosure U₁.functionField Ω₁ := inferInstance
  let : IsSepClosure U₂.functionField Ω₂ := inferInstance
  let : Algebra (RatFunc κ) Ω₁ := rationalConfigurationGeometricAmbientAlgebra k κ s Ω₁
  let : Algebra (RatFunc κ) Ω₂ := rationalConfigurationGeometricAmbientAlgebra k κ t Ω₂
  let : Algebra κ Ω₁ := rationalConfigurationConstantAmbientAlgebra k κ s Ω₁
  let : Algebra κ Ω₂ := rationalConfigurationConstantAmbientAlgebra k κ t Ω₂
  let : IsScalarTower (RatFunc κ) U₁.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (RatFunc κ) U₂.functionField Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω₁ := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω₁
  let : IsAlgClosure (RatFunc κ) Ω₂ := rationalConfigurationAmbient_isAlgClosure_geometric k κ t Ω₂
  let : IsSepClosure (RatFunc κ) Ω₁ := inferInstance
  let : IsSepClosure (RatFunc κ) Ω₂ := inferInstance
  let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
  let : Algebra.EssFiniteType (Polynomial κ) (RatFunc κ) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (Polynomial κ))
  let : Algebra.EssFiniteType κ (RatFunc κ) :=
    Algebra.EssFiniteType.comp κ (Polynomial κ) (RatFunc κ)
  let : Finite (M.openBoundaryPlaces j₂) := rationalConfigurationBoundaryPlaces_finite k κ t
  let Q₁ := M.boundaryNormalizationPrimes (Ω := Ω₁) j₁
  let Q₂ := M.boundaryNormalizationPrimes (Ω := Ω₂) j₂
  let : ∀ v : M.openBoundaryPlaces j₁, (Q₁ v).IsMaximal := fun v => inferInstance
  let : ∀ v : M.openBoundaryPlaces j₂, (Q₂ v).IsMaximal := fun v => inferInstance
  have hj₁ : DenseRange j₁ := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hj₂ : DenseRange j₂ := rationalConfigurationBaseChangeChart_denseRange k κ t
  have hf₁ : algebraMap (RatFunc κ) U₁.functionField =
      (j₁.denseFieldMap hj₁).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hf₂ : algebraMap (RatFunc κ) U₂.functionField =
      (j₂.denseFieldMap hj₂).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ t
  let Γ₁ := rationalConfigurationGeometricGroup k κ s Ω₁
  let Γ₂ := rationalConfigurationGeometricGroup k κ t Ω₂
  let B₂ := TopologicalAbelianization Γ₂
  let P₁ := rationalConfigurationProPGroup k κ s Ω₁ ell
  let P₂ := rationalConfigurationProPGroup k κ t Ω₂ ell
  let π₁ := rationalConfigurationProPProjection k κ s Ω₁ ell
  let π₂ := rationalConfigurationProPProjection k κ t Ω₂ ell
  let L₁ := rationalConfigurationProPAbelianizationEquiv k κ s Ω₁ ell
  let L₂ := rationalConfigurationProPAbelianizationEquiv k κ t Ω₂ ell
  let α₀ : AbelianProPQuotient ell Γ₁ ≃ₜ* AbelianProPQuotient ell Γ₂ :=
    (L₁.trans α).trans L₂.symm
  let S := (primeToRootsSystem κ κ).inverseLimit
  let b₂ : M.openBoundaryPlaces j₂ → S →ₜ* B₂ := boundaryPlaceInertiaHom M j₂ hj₂ hf₂ Q₂
  let c₂ : M.openBoundaryPlaces j₁ → S →ₜ* B₂ := fun v => b₂ (τ v)
  have hu₀ (v : M.openBoundaryPlaces j₁) (a : ℤ_[ell]) :
      α₀ (primaryQuotientMap ell (boundaryPlaceInertiaHom M j₁ hj₁ hf₁ Q₁ v)
          (e (Multiplicative.ofAdd a))) =
        primaryQuotientMap ell (c₂ v) (e (Multiplicative.ofAdd (u * a))) := by
    apply L₂.injective
    change L₂ (L₂.symm (α (L₁ _))) = L₂ _
    exact (L₂.apply_symm_apply _).trans (hu v a)
  let f₁ := rationalConfigurationRetainedCharacterOnPrimary k κ s Ω₁ ell χ₁
  let f₂ := rationalConfigurationRetainedCharacterOnPrimary k κ t Ω₂ ell χ₂
  let qB₂ : B₂ →ₜ* AbelianProPQuotient ell Γ₂ :=
    ContinuousMonoidHom.quotientMk (proCResidualCore (FiniteGroupClass.pGroup ell) B₂)
  let χB₂ := (f₂.comp (ContinuousMonoidHom.ofClass L₂)).comp qB₂
  have hn : IsUnit ((n : ℕ) : κ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) κ))
  let ξ₂ := U₂.genericExtensionMorphism Ω₂
  let y₂ := kummerEtaleClass M (M.openBoundaryPlaces j₂) n w₂ j₂ hj₂
    (M.place_not_mem_openBoundaryPlaces j₂) hn ξ₂
  have hvalues (v : M.openBoundaryPlaces j₁) (z₀ : S) :
      χB₂ (c₂ v z₀) =
        (show rootsOfUnity (n : ℕ) κ from (primeToRootsSystem κ κ).projection ⟨n.val, hn⟩ z₀) ^
          ((v.val.ord (w₁.val : RatFunc κ) : ZMod (n : ℕ))).val := by
    let g := boundaryPlaceInertiaLift M j₂ hj₂ hf₂ Q₂ (τ v) z₀
    have hcomp := maximalProPAbelianizationEquiv_apply_mk ell π₂
      (rationalConfigurationProPProjection_isMaximal k κ t Ω₂ ell) g
    have hmk : χB₂ (c₂ v z₀) = f₂ (TopologicalAbelianization.mk P₂ (π₂ g)) :=
      congrArg f₂ hcomp
    calc
      χB₂ (c₂ v z₀) = f₂ (TopologicalAbelianization.mk P₂ (π₂ g)) := hmk
      _ = χ₂ (arithmeticProPMetabelianMk ell q₂
          (rationalConfigurationGeometricInclusion k κ t Ω₂ g)) :=
        rationalConfigurationRetainedCharacterOnPrimary_mk k κ t Ω₂ ell χ₂ g
      _ = rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂ g := hχ₂ g
      _ = (show rootsOfUnity (n : ℕ) κ from h1AbelianCharacter A ξ₂ y₂ (c₂ v z₀)) :=
        (namedKummerMonodromy_eq_abelianCohomology M n hn j₂ hj₂ w₂ ξ₂ g).symm
      _ = _ :=
        (namedKummer_character_boundary_value M j₂ hj₂ hf₂ Q₂ n hn w₂ (τ v) z₀).trans
          (congrArg (fun d : ℤ =>
            (show rootsOfUnity (n : ℕ) κ from
              (primeToRootsSystem κ κ).projection ⟨n.val, hn⟩ z₀) ^
              ((d : ZMod (n : ℕ))).val) (hord v))
  have hg : genusFF κ (RatFunc κ) = 0 := AlgebraicCurve.genusFF_ratFunc_eq_zero_of_isAlgClosed κ
  have hcomp := namedKummer_character_primary_transport M j₁ hj₁ hf₁ Q₁ ell r n hnp hn hg
    w₁ c₂ α₀ e u hu₀ χB₂ hvalues
  have hkill (ζ : rootsOfUnity (n : ℕ) κ) : ζ ^ ell ^ r = 1 := by
    apply Subtype.ext
    rw [← hnp]
    exact (mem_rootsOfUnity (n : ℕ) ζ.val).mp ζ.property
  have hχB₂ (z₂ : AbelianProPQuotient ell Γ₂) :
      finitePrimaryCharacter ell χB₂ r hkill z₂ = f₂ (L₂ z₂) := by
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective
      (proCResidualCore (FiniteGroupClass.pGroup ell) B₂) z₂
    exact finitePrimaryCharacter_mk ell χB₂ r hkill g₂
  obtain ⟨g₁, rfl⟩ := TopologicalAbelianization.surjective_mk P₁ z
  obtain ⟨g, rfl⟩ :=
    (rationalConfigurationProPProjection_isMaximal k κ s Ω₁ ell).surjective_π g₁
  let b := TopologicalAbelianization.mk Γ₁ g
  let x := AbelianProPQuotient.mk ell Γ₁ g
  let ξ₁ := U₁.genericExtensionMorphism Ω₁
  let y₁ := kummerEtaleClass M (M.openBoundaryPlaces j₁) n w₁ j₁ hj₁
    (M.place_not_mem_openBoundaryPlaces j₁) hn ξ₁
  have hL₁ : L₁ x = TopologicalAbelianization.mk P₁ (π₁ g) :=
    maximalProPAbelianizationEquiv_apply_mk ell π₁
      (rationalConfigurationProPProjection_isMaximal k κ s Ω₁ ell) g
  have hL₂ : L₂ (α₀ x) = α (L₁ x) := L₂.apply_symm_apply _
  have hresult :
      finitePrimaryCharacter ell χB₂ r hkill (α₀ x) =
        h1AbelianCharacter A ξ₁ y₁ b ^ (u.toZModPow r).val :=
    hcomp b
  have hχ (g₀ : Γ₁) : h1AbelianCharacter A ξ₁ y₁ (TopologicalAbelianization.mk Γ₁ g₀) =
      f₁ (TopologicalAbelianization.mk P₁ (π₁ g₀)) :=
    (namedKummerMonodromy_eq_abelianCohomology M n hn j₁ hj₁ w₁ ξ₁ g₀).trans
      ((hχ₁ g₀).symm.trans
        (rationalConfigurationRetainedCharacterOnPrimary_mk k κ s Ω₁ ell χ₁ g₀).symm)
  calc
    f₂ (α (TopologicalAbelianization.mk P₁ (π₁ g))) =
        f₂ (L₂ (α₀ x)) := congrArg f₂ ((congrArg α hL₁.symm).trans hL₂.symm)
    _ = finitePrimaryCharacter ell χB₂ r hkill (α₀ x) := (hχB₂ (α₀ x)).symm
    _ = (show rootsOfUnity (n : ℕ) κ from h1AbelianCharacter A ξ₁ y₁ b) ^
        (u.toZModPow r).val := hresult
    _ = f₁ (TopologicalAbelianization.mk P₁ (π₁ g)) ^ (u.toZModPow r).val :=
      congrArg (· ^ (u.toZModPow r).val) (hχ g)

end AnabelianGeometry.WeightFiltration
