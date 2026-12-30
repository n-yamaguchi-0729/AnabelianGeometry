module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.SplitNamedCyclicPrimaryComparison

/-! # The named Kummer character under the primary geometric isomorphism -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups.Cohomology AlgebraicCurve.CurveModel.OpenKummer
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance abelianComparisonGeometryChart
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (s : Finset (Projectivization k (k × k))) :
    IsOpenImmersion (show originalFieldGeometricScheme k κ s ⟶
      (projectiveLineRatFuncModel κ).C from rationalConfigurationBaseChangeChart k κ s) :=
  rationalConfigurationBaseChangeChart_isOpenImmersion k κ s

local instance abelianComparisonTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

/-- A primary isomorphism with common boundary multiplier carries the original
named finite characters by that multiplier whenever their cusp orders agree. -/
theorem splitNamedKummer_character_transport_of_primary
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    (s t : Finset (Projectivization k (k × k)))
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme k κ t).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme k κ t).functionField Ω₂]
    (p : ℕ) [Fact p.Prime] (r : ℕ) (n : ℕ+) (hnp : (n : ℕ) = p ^ r)
    (w₁ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s)) n)
    (w₂ : Pic0.openKummerUnits κ (RatFunc κ)
      ((projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ t)) n)
    (α : TopologicalAbelianization (rationalConfigurationProPGroup k κ s Ω₁ p) ≃ₜ*
      TopologicalAbelianization (rationalConfigurationProPGroup k κ t Ω₂ p))
    (τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t))
    (hord : ∀ v, (τ v).val.ord (w₂.val : RatFunc κ) = v.val.ord (w₁.val : RatFunc κ))
    (e : Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit))
    (u : ℤ_[p])
    (hu : ∀ v (z : ℤ_[p]),
      α (rationalConfigurationPrimaryBoundaryHom k κ s Ω₁ p v (e (Multiplicative.ofAdd z))) =
        rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ p (τ v)
          (e (Multiplicative.ofAdd (u * z))))
    (g₁ : rationalConfigurationGeometricGroup k κ s Ω₁)
    (g₂ : rationalConfigurationGeometricGroup k κ t Ω₂)
    (h : α (TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ s Ω₁ p g₁)) =
      TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ t Ω₂ p g₂)) :
    rationalConfigurationNamedKummerCharacter k κ t Ω₂ n w₂ g₂ =
      rationalConfigurationNamedKummerCharacter k κ s Ω₁ n w₁ g₁ ^ (u.toZModPow r).val := by
  let U₁ := originalFieldGeometricScheme k κ s
  let U₂ := originalFieldGeometricScheme k κ t
  let M := projectiveLineRatFuncModel κ
  let j₁ : U₁ ⟶ M.C := rationalConfigurationBaseChangeChart k κ s
  let j₂ : U₂ ⟶ M.C := rationalConfigurationBaseChangeChart k κ t
  let : IsOpenImmersion j₁ := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ s))
  let : IsOpenImmersion j₂ := inferInstanceAs
    (IsOpenImmersion (rationalConfigurationBaseChangeChart k κ t))
  let : CharZero U₁.functionField := Algebra.charZero_of_charZero (R := κ) (A := U₁.functionField)
  let : CharZero U₂.functionField := Algebra.charZero_of_charZero (R := κ) (A := U₂.functionField)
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
  let L₁ := rationalConfigurationProPAbelianizationEquiv k κ s Ω₁ p
  let L₂ := rationalConfigurationProPAbelianizationEquiv k κ t Ω₂ p
  let α₀ : AbelianProPQuotient p Γ₁ ≃ₜ* AbelianProPQuotient p Γ₂ :=
    (L₁.trans α).trans L₂.symm
  let S := (primeToRootsSystem κ κ).inverseLimit
  let b₂ : M.openBoundaryPlaces j₂ → S →ₜ* B₂ := boundaryPlaceInertiaHom M j₂ hj₂ hf₂ Q₂
  let c₂ : M.openBoundaryPlaces j₁ → S →ₜ* B₂ := fun v => b₂ (τ v)
  have hu₀ (v : M.openBoundaryPlaces j₁) (z : ℤ_[p]) :
      α₀ (primaryQuotientMap p (boundaryPlaceInertiaHom M j₁ hj₁ hf₁ Q₁ v)
          (e (Multiplicative.ofAdd z))) =
        primaryQuotientMap p (c₂ v) (e (Multiplicative.ofAdd (u * z))) := by
    apply L₂.injective
    change L₂ (L₂.symm (α (L₁ _))) = L₂ _
    exact (L₂.apply_symm_apply _).trans (hu v z)
  let hn : IsUnit ((n : ℕ) : κ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : TopologicalSpace (rootsOfUnity (n : ℕ) κ) := ⊥
  let : DiscreteTopology (rootsOfUnity (n : ℕ) κ) := ⟨rfl⟩
  let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) κ))
  let ξ₁ := U₁.genericExtensionMorphism Ω₁
  let ξ₂ := U₂.genericExtensionMorphism Ω₂
  let y₁ := kummerEtaleClass M (M.openBoundaryPlaces j₁) n w₁ j₁ hj₁
    (M.place_not_mem_openBoundaryPlaces j₁) hn ξ₁
  let y₂ := kummerEtaleClass M (M.openBoundaryPlaces j₂) n w₂ j₂ hj₂
    (M.place_not_mem_openBoundaryPlaces j₂) hn ξ₂
  let χ : B₂ →ₜ* rootsOfUnity (n : ℕ) κ := h1AbelianCharacter A ξ₂ y₂
  have hvalues (v : M.openBoundaryPlaces j₁) (z : S) :
      χ (c₂ v z) =
        (show rootsOfUnity (n : ℕ) κ from (primeToRootsSystem κ κ).projection ⟨n.val, hn⟩ z) ^
          ((v.val.ord (w₁.val : RatFunc κ) : ZMod (n : ℕ))).val := by
    exact (namedKummer_character_boundary_value M j₂ hj₂ hf₂ Q₂ n hn w₂ (τ v) z).trans
      (congrArg (fun d : ℤ =>
        (show rootsOfUnity (n : ℕ) κ from
          (primeToRootsSystem κ κ).projection ⟨n.val, hn⟩ z) ^
          ((d : ZMod (n : ℕ))).val) (hord v))
  have hg : genusFF κ (RatFunc κ) = 0 := AlgebraicCurve.genusFF_ratFunc_eq_zero_of_isAlgClosed κ
  have hcomp := namedKummer_character_primary_transport M j₁ hj₁ hf₁ Q₁ p r n hnp hn hg
    w₁ c₂ α₀ e u hu₀ χ hvalues (TopologicalAbelianization.mk Γ₁ g₁)
  have hα : α₀ (AbelianProPQuotient.mk p Γ₁ g₁) = AbelianProPQuotient.mk p Γ₂ g₂ := by
    apply L₂.injective
    change L₂ (L₂.symm (α (L₁ _))) = L₂ _
    rw [L₂.apply_symm_apply]
    exact h
  change finitePrimaryCharacter p χ r _ (α₀ (AbelianProPQuotient.mk p Γ₁ g₁)) =
    h1AbelianCharacter A ξ₁ y₁ (TopologicalAbelianization.mk Γ₁ g₁) ^ (u.toZModPow r).val at hcomp
  rw [hα] at hcomp
  change finitePrimaryCharacter p χ r _ (QuotientGroup.mk' _ (TopologicalAbelianization.mk Γ₂ g₂)) =
    _ at hcomp
  rw [finitePrimaryCharacter_mk] at hcomp
  change h1AbelianCharacter A ξ₂ y₂ (TopologicalAbelianization.mk Γ₂ g₂) = _ at hcomp
  rw [h1AbelianCharacter_apply_mk, h1AbelianCharacter_apply_mk,
    h1Character_openKummer, h1Character_openKummer] at hcomp
  exact hcomp

end AnabelianGeometry.WeightFiltration
