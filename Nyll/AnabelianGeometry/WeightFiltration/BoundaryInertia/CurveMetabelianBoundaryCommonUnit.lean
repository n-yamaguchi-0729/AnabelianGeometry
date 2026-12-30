/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.CuspidalInertia.CurveBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveMetabelianBoundaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryRangeComparison

/-! # A common unit on original geometric metabelian inertia parameters -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.WeightFiltration

local instance curveMetabelianBoundaryAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

variable
    {F₁ : Type} [Field F₁] [Algebra K F₁] [IsCurveOver K F₁]
    (M₁ : CurveModel K F₁)
    {X₁ : Scheme} [IsIntegral X₁] [CompactSpace X₁]
    (j₁ : X₁ ⟶ M₁.C) [IsOpenImmersion j₁] (hj₁ : DenseRange j₁)
    [Algebra F₁ X₁.functionField]
    (hf₁ : algebraMap F₁ X₁.functionField =
      (j₁.denseFieldMap hj₁).comp M₁.ffEquiv.toRingHom)
    {Ω₁ : Type} [Field Ω₁] [Algebra X₁.functionField Ω₁] [Algebra F₁ Ω₁]
    [IsScalarTower F₁ X₁.functionField Ω₁]
    [IsSepClosed Ω₁] [IsSepClosure X₁.functionField Ω₁] [IsSepClosure F₁ Ω₁]
    [∀ v : M₁.openBoundaryPlaces j₁, Algebra v.val.toValuationSubring Ω₁]
    [∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower v.val.toValuationSubring F₁ Ω₁]
    [Algebra K Ω₁]
    [∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower K v.val.toValuationSubring Ω₁]
    (Q₁ : ∀ v : M₁.openBoundaryPlaces j₁,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₁))
    [∀ v, (Q₁ v).IsMaximal]
    [Finite (M₁.openBoundaryPlaces j₁)]
    [Nontrivial (M₁.openBoundaryPlaces j₁)]

local notation "G₁" => Aut (FiniteEtale.fiber
  (Spec.map (CommRingCat.ofHom (algebraMap X₁.functionField Ω₁)) ≫
    X₁.fromSpecStalk (genericPoint X₁)))
local notation "B₁" => TopologicalAbelianization G₁

variable
    {F₂ : Type} [Field F₂] [Algebra K F₂] [IsCurveOver K F₂]
    (M₂ : CurveModel K F₂)
    {X₂ : Scheme} [IsIntegral X₂] [CompactSpace X₂]
    (j₂ : X₂ ⟶ M₂.C) [IsOpenImmersion j₂] (hj₂ : DenseRange j₂)
    [Algebra F₂ X₂.functionField]
    (hf₂ : algebraMap F₂ X₂.functionField =
      (j₂.denseFieldMap hj₂).comp M₂.ffEquiv.toRingHom)
    {Ω₂ : Type} [Field Ω₂] [Algebra X₂.functionField Ω₂] [Algebra F₂ Ω₂]
    [IsScalarTower F₂ X₂.functionField Ω₂]
    [IsSepClosed Ω₂] [IsSepClosure X₂.functionField Ω₂] [IsSepClosure F₂ Ω₂]
    [∀ v : M₂.openBoundaryPlaces j₂, Algebra v.val.toValuationSubring Ω₂]
    [∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower v.val.toValuationSubring F₂ Ω₂]
    [Algebra K Ω₂]
    [∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower K v.val.toValuationSubring Ω₂]
    (Q₂ : ∀ v : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₂))
    [∀ v, (Q₂ v).IsMaximal]
    [Finite (M₂.openBoundaryPlaces j₂)]
    [Nontrivial (M₂.openBoundaryPlaces j₂)]

local notation "G₂" => Aut (FiniteEtale.fiber
  (Spec.map (CommRingCat.ofHom (algebraMap X₂.functionField Ω₂)) ≫
    X₂.fromSpecStalk (genericPoint X₂)))
local notation "B₂" => TopologicalAbelianization G₂

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Once the original geometric inertia subgroups correspond up to conjugacy,
the original diagonal boundary relation forces one unit in all their roots
parameters. It acts under the same chosen conjugators. -/
theorem actual_curve_metabelianBoundary_common_unit
    (ell : ℕ) [Fact ell.Prime] :
    let T := (primeToRootsSystem K K).inverseLimit
    let R := T ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) T
    let P₁ := G₁ ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G₁
    let P₂ := G₂ ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G₂
    let π₁ : G₁ →ₜ* P₁ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) G₁)
    let π₂ : G₂ →ₜ* P₂ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) G₂)
    let μ₁ := proPMetabelianMk ell G₁
    let μ₂ := proPMetabelianMk ell G₂
    let J₁ := fun v : M₁.openBoundaryPlaces j₁ =>
      (genericPlaceInertia X₁ v.val (Q₁ v)).map μ₁.toMonoidHom
    let J₂ := fun v : M₂.openBoundaryPlaces j₂ =>
      (genericPlaceInertia X₂ v.val (Q₂ v)).map μ₂.toMonoidHom
    let B₁' := fun v : M₁.openBoundaryPlaces j₁ =>
      (genericPlaceInertia X₁ v.val (Q₁ v)).map
        ((TopologicalAbelianization.mkₜ P₁).comp π₁).toMonoidHom
    let B₂' := fun v : M₂.openBoundaryPlaces j₂ =>
      (genericPlaceInertia X₂ v.val (Q₂ v)).map
        ((TopologicalAbelianization.mkₜ P₂).comp π₂).toMonoidHom
    ∀ (f : MaxSolvQuot P₁ 2 ≃ₜ* MaxSolvQuot P₂ 2)
      (τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂)
      (b₁ : M₁.openBoundaryPlaces j₁ → R →ₜ* MaxSolvQuot P₁ 2)
      (b₂ : M₂.openBoundaryPlaces j₂ → R →ₜ* MaxSolvQuot P₂ 2),
    (∀ v, b₁ v = (curveMetabelianBoundaryParameter M₁ j₁ hj₁ hf₁ Q₁ ell v).val) →
    (∀ v, b₂ v = (curveMetabelianBoundaryParameter M₂ j₂ hj₂ hf₂ Q₂ ell v).val) →
    (∀ v, ∃ d : MaxSolvQuot P₂ 2,
      ((J₁ v).map f.toMonoidHom).map (MulAut.conj d).toMonoidHom = J₂ (τ v)) →
    (∀ v, (B₁' v).map (metabelianInducedAbelianEquiv f).toMonoidHom = B₂' (τ v)) ∧
    ∃ (e : Multiplicative ℤ_[ell] ≃ₜ* R) (unit : ℤ_[ell]ˣ),
      ∀ v, ∃ d : MaxSolvQuot P₂ 2,
        ((J₁ v).map f.toMonoidHom).map (MulAut.conj d).toMonoidHom = J₂ (τ v) ∧
        ∀ a : ℤ_[ell], MulAut.conj d (f (b₁ v (e (Multiplicative.ofAdd a)))) =
          b₂ (τ v) (e (Multiplicative.ofAdd (unit.val * a))) := by
  intro T R P₁ P₂ π₁ π₂ μ₁ μ₂ J₁ J₂ B₁' B₂' f τ b₁ b₂ hb₁ hb₂ hτ
  have hπ₁ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π₁.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  have hπ₂ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π₂.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  let L₁ := maximalProPAbelianizationEquiv ell π₁ hπ₁
  let L₂ := maximalProPAbelianizationEquiv ell π₂ hπ₂
  let α := metabelianInducedAbelianEquiv f
  let α₀ := (L₁.toMulEquiv.trans α.toMulEquiv).trans L₂.symm.toMulEquiv
  let A₁ := fun v => primaryQuotientMap ell (boundaryPlaceInertiaHom M₁ j₁ hj₁ hf₁ Q₁ v)
  let A₂ := fun w => primaryQuotientMap ell (boundaryPlaceInertiaHom M₂ j₂ hj₂ hf₂ Q₂ w)
  have hα : L₂.toMonoidHom.comp α₀.toMonoidHom = α.toMonoidHom.comp L₁.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    exact L₂.apply_symm_apply (α (L₁ x))
  have hrange (v : M₁.openBoundaryPlaces j₁) :
      (A₁ v).toMonoidHom.range.map α₀.toMonoidHom = (A₂ (τ v)).toMonoidHom.range := by
    obtain ⟨d, hd⟩ := hτ v
    let ρ₁ := metabelianAbelianProjection P₁
    let ρ₂ := metabelianAbelianProjection P₂
    let S₁ := (A₁ v).toMonoidHom.range
    let S₂ := (A₂ (τ v)).toMonoidHom.range
    have h₁ : S₁.map L₁.toMonoidHom = (J₁ v).map ρ₁.toMonoidHom :=
      (map_primary_boundaryPlaceInertiaHom_range M₁ j₁ hj₁ hf₁ Q₁ ell π₁ hπ₁ v).trans
        (primaryRange_eq_mapped_metabelian ell G₁ (genericPlaceInertia X₁ v.val (Q₁ v))).symm
    have h₂ : S₂.map L₂.toMonoidHom = (J₂ (τ v)).map ρ₂.toMonoidHom :=
      (map_primary_boundaryPlaceInertiaHom_range M₂ j₂ hj₂ hf₂ Q₂ ell π₂ hπ₂ (τ v)).trans
        (primaryRange_eq_mapped_metabelian ell G₂
          (genericPlaceInertia X₂ (τ v).val (Q₂ (τ v)))).symm
    apply Subgroup.map_injective (f := L₂.toMonoidHom) L₂.injective
    change (S₁.map α₀.toMonoidHom).map L₂.toMonoidHom = S₂.map L₂.toMonoidHom
    rw [Subgroup.map_map, hα, ← Subgroup.map_map, h₁, h₂]
    exact primaryRanges_of_metabelianConjugacy f (J₁ v) (J₂ (τ v)) d hd
  obtain ⟨e, unit, hu⟩ :=
    actual_boundary_primary_common_unit M₁ j₁ hj₁ hf₁ Q₁ M₂ j₂ hj₂ hf₂ Q₂ ell τ α₀ hrange
  refine ⟨?_, e, unit, ?_⟩
  · intro v
    obtain ⟨d, hd⟩ := hτ v
    have h₁ : (J₁ v).map (metabelianAbelianProjection P₁).toMonoidHom = B₁' v :=
      primaryRange_eq_mapped_metabelian ell G₁ (genericPlaceInertia X₁ v.val (Q₁ v))
    have h₂ : (J₂ (τ v)).map (metabelianAbelianProjection P₂).toMonoidHom = B₂' (τ v) :=
      primaryRange_eq_mapped_metabelian ell G₂ (genericPlaceInertia X₂ (τ v).val (Q₂ (τ v)))
    exact (congrArg (fun J => J.map α.toMonoidHom) h₁.symm).trans
      ((primaryRanges_of_metabelianConjugacy f (J₁ v) (J₂ (τ v)) d hd).trans h₂)
  intro v
  obtain ⟨d, hd⟩ := hτ v
  refine ⟨d, hd, ?_⟩
  intro a
  rw [hb₁ v, hb₂ (τ v)]
  let b := (curveMetabelianBoundaryParameter M₁ j₁ hj₁ hf₁ Q₁ ell v).val
  let c := (curveMetabelianBoundaryParameter M₂ j₂ hj₂ hf₂ Q₂ ell (τ v)).val
  let x := e (Multiplicative.ofAdd a)
  let y := e (Multiplicative.ofAdd (unit.val * a))
  have hb := (curveMetabelianBoundaryParameter M₁ j₁ hj₁ hf₁ Q₁ ell v).property
  have hc := (curveMetabelianBoundaryParameter M₂ j₂ hj₂ hf₂ Q₂ ell (τ v)).property
  have hi : Function.Injective (fun t => metabelianAbelianProjection P₂ (c t)) := by
    obtain ⟨w, hw⟩ := exists_ne (τ v)
    exact curveMetabelianBoundaryParameter_abelian_injective
      M₂ j₂ hj₂ hf₂ Q₂ ell (τ v) w hw.symm
  apply inertiaParameter_eq_of_mapped_subgroup f (J₁ v) (J₂ (τ v)) b c d
    (fun t => hb.le ⟨t, rfl⟩) (fun z hz => hc.ge hz) hi hd x y
  calc
    α (metabelianAbelianProjection P₁ (b x)) = α (L₁ (A₁ v x)) :=
      congrArg α (curveMetabelianBoundaryParameter_abelian M₁ j₁ hj₁ hf₁ Q₁ ell v hπ₁ x)
    _ = L₂ (α₀ (A₁ v x)) := (L₂.apply_symm_apply _).symm
    _ = L₂ (A₂ (τ v) y) := congrArg L₂ (hu v a)
    _ = metabelianAbelianProjection P₂ (c y) :=
      (curveMetabelianBoundaryParameter_abelian M₂ j₂ hj₂ hf₂ Q₂ ell (τ v) hπ₂ y).symm

end AnabelianGeometry.WeightFiltration
