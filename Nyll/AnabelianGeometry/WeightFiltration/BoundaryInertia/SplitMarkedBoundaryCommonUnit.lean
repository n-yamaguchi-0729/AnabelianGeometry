module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.CurveBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence

/-!
# Common inertia unit for a split marked isomorphism

The canonical abelian quotient comparison puts the original boundary inertia
ranges in the form used by the exact boundary relation. The common p-adic
unit therefore acts on the original parameterizations of the distinct cusps.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma AnabelianGeometry.CuspidalInertia
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance splitBoundaryAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

section OneConfiguration

variable (k κ : Type) [Field k] [Field κ] [CharZero κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]

omit [CharZero κ] [IsAlgClosed Ω]
  [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω] in
/-- The pro-p projection of the actual configuration has the maximal quotient property. -/
theorem rationalConfigurationProPProjection_isMaximal :
    IsMaximalProCQuotient (FiniteGroupClass.pGroup ell)
      (rationalConfigurationProPProjection k κ s Ω ell).toMonoidHom :=
  isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
    (FiniteGroupClass.pGroup_hereditary ell)

/-- Canonical comparison of the two geometric primary abelian quotient models. -/
def rationalConfigurationProPAbelianizationEquiv :
    AbelianProPQuotient ell (rationalConfigurationGeometricGroup k κ s Ω) ≃ₜ*
      TopologicalAbelianization (rationalConfigurationProPGroup k κ s Ω ell) :=
  maximalProPAbelianizationEquiv ell (rationalConfigurationProPProjection k κ s Ω ell)
    (rationalConfigurationProPProjection_isMaximal k κ s Ω ell)

variable [IsAlgClosed κ]

/-- The primary boundary inertia with its original common roots parameter. -/
def rationalConfigurationPrimaryBoundaryHom
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    ((primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit) →ₜ*
      TopologicalAbelianization (rationalConfigurationProPGroup k κ s Ω ell) := by
  let U := originalFieldGeometricScheme k κ s
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
  let : IsSepClosure U.functionField Ω := inferInstance
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
  let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
  let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
  let : IsSepClosure (RatFunc κ) Ω := inferInstance
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  let : ∀ v : M.openBoundaryPlaces j, (Q v).IsMaximal := fun v => inferInstance
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hf : algebraMap (RatFunc κ) U.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  exact (ContinuousMonoidHom.toContinuousMonoidHom
    (rationalConfigurationProPAbelianizationEquiv k κ s Ω ell)).comp
      (primaryQuotientMap ell (boundaryPlaceInertiaHom M j hj hf Q v))

end OneConfiguration

/-- Recover the common p-adic inertia unit of the original split marked map. -/
theorem bare_rationalConfiguration_markedPrimaryBoundary_common_unit
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (Φ : rationalConfigurationArithmeticProPMetabelianGroup k κ s Ω₁ ell ≃ₜ*
      rationalConfigurationArithmeticProPMetabelianGroup k κ t Ω₂ ell)
    (hΦ : ∀ γ, rationalConfigurationRetainedProjection k κ t Ω₂ ell (Φ γ) =
      rationalConfigurationRetainedProjection k κ s Ω₁ ell γ) :
    let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    ∃ τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t),
      (∀ v, (rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map α.toMonoidHom =
        rationalConfigurationPrimaryInertia k κ t Ω₂ ell (τ v)) ∧
      ∃ e : Multiplicative ℤ_[ell] ≃ₜ*
          ((primeToRootsSystem κ κ).inverseLimit ⧸
            proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit),
        ∃ u : ℤ_[ell]ˣ, ∀ v (a : ℤ_[ell]),
          α (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v
            (e (Multiplicative.ofAdd a))) =
          rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell (τ v)
            (e (Multiplicative.ofAdd ((u : ℤ_[ell]) * a))) := by
  intro α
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
  let : IsAlgClosure (RatFunc κ) Ω₁ :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω₁
  let : IsAlgClosure (RatFunc κ) Ω₂ :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ t Ω₂
  let : IsSepClosure (RatFunc κ) Ω₁ := inferInstance
  let : IsSepClosure (RatFunc κ) Ω₂ := inferInstance
  let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
  let : Finite (M.openBoundaryPlaces j₁) := rationalConfigurationBoundaryPlaces_finite k κ s
  let : Finite (M.openBoundaryPlaces j₂) := rationalConfigurationBoundaryPlaces_finite k κ t
  let : Nontrivial (M.openBoundaryPlaces j₁) :=
    rationalConfigurationBoundaryPlaces_nontrivial k κ s hs
  let : Nontrivial (M.openBoundaryPlaces j₂) :=
    rationalConfigurationBoundaryPlaces_nontrivial k κ t ht
  let Q₁ := M.boundaryNormalizationPrimes (Ω := Ω₁) j₁
  let Q₂ := M.boundaryNormalizationPrimes (Ω := Ω₂) j₂
  let : ∀ v : M.openBoundaryPlaces j₁, (Q₁ v).IsMaximal := fun v => inferInstance
  let : ∀ v : M.openBoundaryPlaces j₂, (Q₂ v).IsMaximal := fun v => inferInstance
  have hj₁ : DenseRange j₁ := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hj₂ : DenseRange j₂ := rationalConfigurationBaseChangeChart_denseRange k κ t
  have hf₁ : algebraMap (RatFunc κ) U₁.functionField =
      (j₁.functionFieldMap hj₁).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  have hf₂ : algebraMap (RatFunc κ) U₂.functionField =
      (j₂.functionFieldMap hj₂).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ t
  let L₁ := rationalConfigurationProPAbelianizationEquiv k κ s Ω₁ ell
  let L₂ := rationalConfigurationProPAbelianizationEquiv k κ t Ω₂ ell
  let α₀ := ((L₁.trans α).trans L₂.symm).toMulEquiv
  have hαcomp : L₂.toMonoidHom.comp α₀.toMonoidHom =
      α.toMonoidHom.comp L₁.toMonoidHom := by
    apply MonoidHom.ext
    intro a
    exact L₂.apply_symm_apply (α (L₁ a))
  obtain ⟨τ, hτ, _⟩ := bare_rationalConfiguration_markedPrimaryBoundary_equiv
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ
  have hrange (v : M.openBoundaryPlaces j₁) :
      (primaryQuotientMap ell (boundaryPlaceInertiaHom M j₁ hj₁ hf₁ Q₁ v)).toMonoidHom.range.map
          α₀.toMonoidHom =
        (primaryQuotientMap ell
          (boundaryPlaceInertiaHom M j₂ hj₂ hf₂ Q₂ (τ v))).toMonoidHom.range := by
    let A₁ : Subgroup (AbelianProPQuotient ell (rationalConfigurationGeometricGroup k κ s Ω₁)) :=
      (primaryQuotientMap ell (boundaryPlaceInertiaHom M j₁ hj₁ hf₁ Q₁ v)).toMonoidHom.range
    let A₂ : Subgroup (AbelianProPQuotient ell (rationalConfigurationGeometricGroup k κ t Ω₂)) :=
      (primaryQuotientMap ell (boundaryPlaceInertiaHom M j₂ hj₂ hf₂ Q₂ (τ v))).toMonoidHom.range
    have hmap₁ : A₁.map L₁.toMonoidHom = rationalConfigurationPrimaryInertia k κ s Ω₁ ell v :=
      map_primary_boundaryPlaceInertiaHom_range M j₁ hj₁ hf₁ Q₁ ell
        (rationalConfigurationProPProjection k κ s Ω₁ ell)
        (rationalConfigurationProPProjection_isMaximal k κ s Ω₁ ell) v
    have hmap₂ : A₂.map L₂.toMonoidHom =
        rationalConfigurationPrimaryInertia k κ t Ω₂ ell (τ v) :=
      map_primary_boundaryPlaceInertiaHom_range M j₂ hj₂ hf₂ Q₂ ell
        (rationalConfigurationProPProjection k κ t Ω₂ ell)
        (rationalConfigurationProPProjection_isMaximal k κ t Ω₂ ell) (τ v)
    change A₁.map α₀.toMonoidHom = A₂
    apply Subgroup.map_injective (f := L₂.toMonoidHom) L₂.injective
    calc
      (A₁.map α₀.toMonoidHom).map L₂.toMonoidHom =
          A₁.map (L₂.toMonoidHom.comp α₀.toMonoidHom) :=
        Subgroup.map_map A₁ L₂.toMonoidHom α₀.toMonoidHom
      _ = A₁.map (α.toMonoidHom.comp L₁.toMonoidHom) :=
        congrArg (fun f => A₁.map f) hαcomp
      _ = (A₁.map L₁.toMonoidHom).map α.toMonoidHom :=
        (Subgroup.map_map A₁ α.toMonoidHom L₁.toMonoidHom).symm
      _ = (rationalConfigurationPrimaryInertia k κ s Ω₁ ell v).map α.toMonoidHom :=
        congrArg (fun S => S.map α.toMonoidHom) hmap₁
      _ = rationalConfigurationPrimaryInertia k κ t Ω₂ ell (τ v) := hτ v
      _ = A₂.map L₂.toMonoidHom := hmap₂.symm
  obtain ⟨e, u, hu⟩ :=
    actual_boundary_primary_common_unit M j₁ hj₁ hf₁ Q₁ M j₂ hj₂ hf₂ Q₂ ell τ α₀ hrange
  refine ⟨τ, hτ, e, u, ?_⟩
  intro v a
  let b := primaryQuotientMap ell (boundaryPlaceInertiaHom M j₁ hj₁ hf₁ Q₁ v)
  let c := primaryQuotientMap ell (boundaryPlaceInertiaHom M j₂ hj₂ hf₂ Q₂ (τ v))
  let z := e (Multiplicative.ofAdd a)
  let w := e (Multiplicative.ofAdd ((u : ℤ_[ell]) * a))
  change α (L₁ (b z)) = L₂ (c w)
  exact (L₂.apply_symm_apply (α (L₁ (b z)))).symm.trans
    (congrArg L₂ (hu v a))

end AnabelianGeometry.WeightFiltration
