module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedInertiaCorrespondence

/-!
# The common inertia unit on original split metabelian subgroups

The primary roots parameter comes from the original boundary inertia lift.
Its abelian parameter is injective, so the common unit acts on the whole
metabelian inertia group after the geometric conjugator has been fixed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.FiniteStepSolvableQuotients
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  rationalConfigurationGeometricField_scalarTower
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc markedCuspSourceCurve
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance metabelianBoundaryUnitAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

local instance metabelianBoundaryUnitTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (MaxSolvQuot G 2) :=
  totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := G) (m := 2))

/-- The original primary roots identify with the whole original metabelian
inertia subgroup, with the prescribed abelian parameter. -/
def rationalConfigurationMetabelianBoundaryParameter
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [Infinite k]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (v : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let R := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let P := rationalConfigurationProPGroup k κ s Ω ell
    { φ : R →ₜ* MaxSolvQuot P 2 //
      φ.toMonoidHom.range = rationalConfigurationMetabelianInertia k κ s Ω ell v ∧
      (∀ a, metabelianAbelianProjection P (φ a) =
        rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v a) ∧
      Function.Injective (rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v) } := by
  intro R P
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
  let : Finite (M.openBoundaryPlaces j) := rationalConfigurationBoundaryPlaces_finite k κ s
  let : Nontrivial (M.openBoundaryPlaces j) :=
    rationalConfigurationBoundaryPlaces_nontrivial k κ s hs
  let Q := M.boundaryNormalizationPrimes (Ω := Ω) j
  let : ∀ w : M.openBoundaryPlaces j, (Q w).IsMaximal := fun w => inferInstance
  have hj : DenseRange j := rationalConfigurationBaseChangeChart_denseRange k κ s
  have hf : algebraMap (RatFunc κ) U.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom :=
    rationalConfigurationGeometricFunctionFieldEquiv_hfield k κ s
  let G := rationalConfigurationGeometricGroup k κ s Ω
  let T := (primeToRootsSystem κ κ).inverseLimit
  let I := rationalConfigurationChosenInertia k κ s Ω v
  let b : T →ₜ* G := boundaryPlaceInertiaLift M j hj hf Q v
  let m : G →ₜ* MaxSolvQuot P 2 := proPMetabelianMk ell G
  let ψ := m.comp b
  let hM := proPMetabelian_hasPGroupOpenNormalBasis ell G
  let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) T)
  let φ : R →ₜ* MaxSolvQuot P 2 := ProCGroups.QuotientGroup.liftₜ _ ψ
    (primaryResidual_le_proP_kernel ell hM ψ)
  have hq (t : T) : φ (q t) = ψ t := rfl
  have hqsurj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hφrange : φ.toMonoidHom.range = ψ.toMonoidHom.range := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨t, rfl⟩ := hqsurj a
      exact ⟨t, (hq t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨q t, hq t⟩
  have hb : b.toMonoidHom.range = I := boundaryPlaceInertiaLift_range M j hj hf Q v
  have hψrange : ψ.toMonoidHom.range = rationalConfigurationMetabelianInertia k κ s Ω ell v :=
    (MonoidHom.range_comp m.toMonoidHom b.toMonoidHom).trans
      (congrArg (fun L : Subgroup G => L.map m.toMonoidHom) hb)
  let B : T →ₜ* TopologicalAbelianization G := boundaryPlaceInertiaHom M j hj hf Q v
  let L := rationalConfigurationProPAbelianizationEquiv k κ s Ω ell
  let F := primaryQuotientMap ell B
  have hB (t : T) : B t = TopologicalAbelianization.mk G (b t) := rfl
  have hα (a : R) : rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v a = L (F a) := rfl
  refine ⟨φ, hφrange.trans hψrange, ?_, ?_⟩
  · intro a
    obtain ⟨t, rfl⟩ := hqsurj a
    calc
      metabelianAbelianProjection P (φ (q t)) =
          TopologicalAbelianization.mk P (rationalConfigurationProPProjection k κ s Ω ell (b t)) :=
        (congrArg (metabelianAbelianProjection P) (hq t)).trans
          (metabelianAbelianProjection_apply_mk P _)
      _ = L (F (q t)) := by
        have hmk := maximalProPAbelianizationEquiv_apply_mk ell
          (rationalConfigurationProPProjection k κ s Ω ell)
          (rationalConfigurationProPProjection_isMaximal k κ s Ω ell) (b t)
        have heq : F (q t) = AbelianProPQuotient.mk ell G (b t) :=
          (primaryQuotientMap_apply_mk ell B t).trans (congrArg (QuotientGroup.mk' _) (hB t))
        exact hmk.symm.trans (congrArg L heq.symm)
      _ = rationalConfigurationPrimaryBoundaryHom k κ s Ω ell v (q t) := (hα _).symm
  · intro a c hac
    apply primaryQuotientMap_injective ell B (boundaryPlaceInertiaHom_injective M j hj hf Q v)
    exact L.injective ((hα a).symm.trans (hac.trans (hα c)))

/-- The common unit acts on the original metabelian inertia parameters for
every cusp after the same geometric conjugation that carries the subgroups. -/
theorem bare_rationalConfiguration_markedMetabelianBoundary_common_unit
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
    let R := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let P₂ := rationalConfigurationProPGroup k κ t Ω₂ ell
    let E := rationalConfigurationMarkedGeometricEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
    ∃ τ : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ s) ≃
          (projectiveLineRatFuncModel κ).openBoundaryPlaces
            (rationalConfigurationBaseChangeChart k κ t),
      ∃ e : Multiplicative ℤ_[ell] ≃ₜ* R,
        ∃ u : ℤ_[ell]ˣ, ∀ v, ∃ d : MaxSolvQuot P₂ 2,
          ((rationalConfigurationMetabelianInertia k κ s Ω₁ ell v).map E.toMonoidHom).map
              (MulAut.conj d).toMonoidHom =
            rationalConfigurationMetabelianInertia k κ t Ω₂ ell (τ v) ∧
          ∀ a : ℤ_[ell],
            let b := (rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ ell v).val
            let c := (rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ ell (τ v)).val
            d * E (b (e (Multiplicative.ofAdd a))) * d⁻¹ =
              c (e (Multiplicative.ofAdd ((u : ℤ_[ell]) * a))) := by
  intro R P₂ E
  obtain ⟨τ, hτ, e, u, hunit⟩ := bare_rationalConfiguration_markedPrimaryBoundary_common_unit
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ
  refine ⟨τ, e, u, ?_⟩
  intro v
  obtain ⟨d, hd⟩ := rationalConfiguration_marked_metabelian_inertia_conjugacy
    k κ s t hs ht Ω₁ Ω₂ ell Φ hΦ v (τ v) (hτ v)
  refine ⟨d, hd, ?_⟩
  intro a b c
  let B := rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω₁ ell v
  let C := rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω₂ ell (τ v)
  let p := e (Multiplicative.ofAdd a)
  let q := e (Multiplicative.ofAdd ((u : ℤ_[ell]) * a))
  have hb : b p ∈ rationalConfigurationMetabelianInertia k κ s Ω₁ ell v :=
    B.property.1.le ⟨p, rfl⟩
  have hc : d * E (b p) * d⁻¹ ∈ rationalConfigurationMetabelianInertia k κ t Ω₂ ell (τ v) :=
    hd.le ⟨E (b p), ⟨b p, hb, rfl⟩, rfl⟩
  obtain ⟨r, hr⟩ := C.property.1.ge hc
  have habConj (z : MaxSolvQuot P₂ 2) : metabelianAbelianProjection P₂ (d * z * d⁻¹) =
      metabelianAbelianProjection P₂ z := by
    rw [map_mul, map_mul, map_inv, mul_comm (metabelianAbelianProjection P₂ d),
      mul_inv_cancel_right]
  have hab : metabelianAbelianProjection P₂ (c r) =
      rationalConfigurationPrimaryBoundaryHom k κ t Ω₂ ell (τ v) q := by
    calc
      metabelianAbelianProjection P₂ (c r) =
          metabelianAbelianProjection P₂ (d * E (b p) * d⁻¹) :=
        congrArg (metabelianAbelianProjection P₂) hr
      _ = metabelianAbelianProjection P₂ (E (b p)) := habConj _
      _ = rationalConfigurationMarkedPrimaryEquiv k κ s t Ω₁ Ω₂ ell Φ hΦ
          (metabelianAbelianProjection _ (b p)) :=
        (metabelianInducedAbelianEquiv_projection E (b p)).symm
      _ = _ := (congrArg (rationalConfigurationMarkedPrimaryEquiv
          k κ s t Ω₁ Ω₂ ell Φ hΦ) (B.property.2.1 p)).trans (hunit v a)
  have hrq : r = q := C.property.2.2 ((C.property.2.1 r).symm.trans hab)
  exact hr.symm.trans (congrArg c hrq)

end AnabelianGeometry.WeightFiltration
