module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryDeterminesAbelianMap
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCommonUnit
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic

/-!
# The actual marked primary map is determined by its boundary parameters
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.CuspidalInertia
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- The primary parameter on a representative of the actual roots quotient. -/
theorem rationalConfigurationPrimaryBoundaryHom_apply_mk
    (k κ : Type) [Field k] [Infinite k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime] :
    let U := originalFieldGeometricScheme k κ s
    let M := projectiveLineRatFuncModel κ
    let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
    let : IsOpenImmersion j := rationalConfigurationBaseChangeChart_isOpenImmersion k κ s
    let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
    let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra k κ s Ω
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    let : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure (RatFunc κ) Ω := rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω
    let : IsSepClosure (RatFunc κ) Ω := inferInstance
    let : IsSepClosure U.functionField Ω := inferInstance
    let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
    let : ∀ v, (Q v).IsMaximal := fun _v => inferInstance
    let hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
    let hf := rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
    let R := proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    ∀ (v : M.openBoundaryPlaces j) (z : (primeToRootsSystem κ κ).inverseLimit),
      rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v (QuotientGroup.mk' R z) =
        TopologicalAbelianization.map (rationalConfigurationProPProjection k κ s Ω ell)
          (boundaryPlaceInertiaHom M j hj hf Q v z) := by
  intro U M j oj cz aF aκ tF tκ closure sepF sepU Q maxQ hj hf R v z
  let π := rationalConfigurationProPProjection k κ s Ω ell
  let L := rationalConfigurationProPAbelianizationEquiv k κ s Ω ell
  let G := π₁ᵉᵗ(Spec.map (CommRingCat.ofHom (algebraMap U.functionField Ω)) ≫
    U.fromSpecStalk (genericPoint U))
  let : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  let b : (primeToRootsSystem κ κ).inverseLimit →ₜ* TopologicalAbelianization G :=
    boundaryPlaceInertiaHom M j hj hf Q v
  change L (primaryQuotientMap (B := TopologicalAbelianization G) ell b
    (QuotientGroup.mk' R z)) = TopologicalAbelianization.map π (b z)
  rw [primaryQuotientMap_apply_mk]
  obtain ⟨a, ha⟩ := TopologicalAbelianization.surjective_mk _ (b z)
  rw [← ha]
  exact maximalProPAbelianizationEquiv_apply_mk ell π
    (rationalConfigurationProPProjection_isMaximal k κ s Ω ell) a

/-- Two original split marked maps agreeing on each literal primary boundary
parameter agree on the entire geometric primary abelianization. -/
theorem bare_rationalConfiguration_markedPrimary_eq_of_boundary_parameters
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime] :
    let q := (rationalConfigurationRetainedProjection k κ s Ω₁ ell).toMonoidHom
    let r := (rationalConfigurationRetainedProjection k κ t Ω₂ ell).toMonoidHom
    ∀ e f : OverQuotientEquiv q r,
      let α := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell e.val e.property
      let β := rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell f.val f.property
      (∀ (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart k κ s)) z,
        α (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v z) =
          β (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v z)) →
      α = β := by
  intro q r e f α β h
  let U := originalFieldGeometricScheme k κ s
  let M := projectiveLineRatFuncModel κ
  let j : U ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
  let : Algebra.EssFiniteType (Polynomial κ) (RatFunc κ) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc κ) (nonZeroDivisors (Polynomial κ))
  let : Algebra.EssFiniteType κ (RatFunc κ) :=
    Algebra.EssFiniteType.comp κ (Polynomial κ) (RatFunc κ)
  let : IsCurveOver κ (RatFunc κ) := AlgebraicCurve.instIsCurveOverRatFunc κ
  let : Algebra (RatFunc κ) Ω₁ := rationalConfigurationGeometricAmbientAlgebra k κ s Ω₁
  let : Algebra κ Ω₁ := rationalConfigurationConstantAmbientAlgebra k κ s Ω₁
  let : IsScalarTower (RatFunc κ) U.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ (RatFunc κ) Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsAlgClosure (RatFunc κ) Ω₁ :=
    rationalConfigurationAmbient_isAlgClosure_geometric k κ s Ω₁
  let : IsSepClosure (RatFunc κ) Ω₁ := inferInstance
  let : IsSepClosure U.functionField Ω₁ := inferInstance
  let Q := M.boundaryNormalizationPrimes (Ω := Ω₁) j
  let : ∀ v, (Q v).IsMaximal := fun v => inferInstance
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hf : algebraMap (RatFunc κ) U.functionField =
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  let π := rationalConfigurationProPProjection k κ s Ω₁ ell
  let R := proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
  have hb (v : M.openBoundaryPlaces j) (z : (primeToRootsSystem κ κ).inverseLimit) :
      rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ ell v (QuotientGroup.mk' R z) =
        TopologicalAbelianization.map π (boundaryPlaceInertiaHom M j hj hf Q v z) := by
    exact rationalConfigurationPrimaryBoundaryHom_apply_mk k κ s Ω₁ ell v z
  have he := continuousMonoidHom_eq_of_proP_boundary_parameters M j hj hf Q
    (genusFF_ratFunc_eq_zero_of_isAlgClosed κ) ell
    (ContinuousMonoidHom.toContinuousMonoidHom α) (ContinuousMonoidHom.toContinuousMonoidHom β)
    (fun v z => by
      change α (TopologicalAbelianization.map π (boundaryPlaceInertiaHom M j hj hf Q v z)) =
        β (TopologicalAbelianization.map π (boundaryPlaceInertiaHom M j hj hf Q v z))
      simpa only [hb v z] using h v (QuotientGroup.mk' R z))
  apply ContinuousMulEquiv.ext
  intro a
  exact DFunLike.congr_fun he a

end AnabelianGeometry.WeightFiltration
