/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.CuspidalInertia.PrimaryBoundaryCommonUnit
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaCoordinateSeparation

/-!
# A common primary inertia unit for two actual curves

The hypotheses retain only the preceding peripheral step: a bijection of actual boundary
places and preservation of their primary inertia ranges. Injectivity, the exact diagonal
relations, and the p-adic parameter are supplied by the existing geometric boundary sequence
and the full roots system.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.CuspidalInertia

local instance curveBoundaryAbelianTDS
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

/-- Actual geometric boundary maps have a single common primary unit after their
primary inertia ranges have been identified. -/
theorem actual_boundary_primary_common_unit
    (p : ℕ) [Fact p.Prime]
    (τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂)
    (α : (B₁ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) B₁) ≃*
      (B₂ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) B₂))
    (hrange : ∀ v : M₁.openBoundaryPlaces j₁,
      (primaryQuotientMap p (boundaryPlaceInertiaHom M₁ j₁ hj₁ hf₁ Q₁ v)).toMonoidHom.range.map
          α.toMonoidHom =
        (primaryQuotientMap p
          (boundaryPlaceInertiaHom M₂ j₂ hj₂ hf₂ Q₂ (τ v))).toMonoidHom.range) :
    ∃ e : Multiplicative ℤ_[p] ≃ₜ*
        ((primeToRootsSystem K K).inverseLimit ⧸ proCResidualCore (FiniteGroupClass.pGroup p)
          (primeToRootsSystem K K).inverseLimit),
      ∃ u : ℤ_[p]ˣ, ∀ (v : M₁.openBoundaryPlaces j₁) (a : ℤ_[p]),
        α (primaryQuotientMap p (boundaryPlaceInertiaHom M₁ j₁ hj₁ hf₁ Q₁ v)
          (e (Multiplicative.ofAdd a))) =
        primaryQuotientMap p (boundaryPlaceInertiaHom M₂ j₂ hj₂ hf₂ Q₂ (τ v))
          (e (Multiplicative.ofAdd ((u : ℤ_[p]) * a))) := by
  classical
  let : Fintype (M₁.openBoundaryPlaces j₁) := Fintype.ofFinite _
  let : Fintype (M₂.openBoundaryPlaces j₂) := Fintype.ofFinite _
  let b := boundaryPlaceInertiaHom M₁ j₁ hj₁ hf₁ Q₁
  let c := fun v => boundaryPlaceInertiaHom M₂ j₂ hj₂ hf₂ Q₂ (τ v)
  have hb (v : M₁.openBoundaryPlaces j₁) : Function.Injective (b v) :=
    boundaryPlaceInertiaHom_injective M₁ j₁ hj₁ hf₁ Q₁ v
  have hc (v : M₁.openBoundaryPlaces j₁) : Function.Injective (c v) :=
    boundaryPlaceInertiaHom_injective M₂ j₂ hj₂ hf₂ Q₂ (τ v)
  have hs (t : (primeToRootsSystem K K).inverseLimit) : (∏ v, b v t) = 1 := by
    have h := boundaryInertiaMap_constant_eq_one M₁ j₁ hj₁ hf₁ Q₁ t
    change Finset.univ.noncommProd (fun v => b v t)
      (fun _ _ _ _ _ => Commute.all _ _) = 1 at h
    simpa only [Finset.noncommProd_eq_prod] using h
  have ht (t : M₁.openBoundaryPlaces j₁ → (primeToRootsSystem K K).inverseLimit)
      (h : (∏ v, c v (t v)) = 1) : ∀ v w, t v = t w := by
    have he : (∏ v, c v (t v)) =
        ∏ w, boundaryPlaceInertiaHom M₂ j₂ hj₂ hf₂ Q₂ w (t (τ.symm w)) := by
      exact Fintype.prod_equiv τ _ _ (fun v => by rw [τ.symm_apply_apply])
    have hmap : boundaryInertiaMap M₂ j₂ hj₂ hf₂ Q₂ (fun w => t (τ.symm w)) = 1 := by
      change Finset.univ.noncommProd
        (fun w => boundaryPlaceInertiaHom M₂ j₂ hj₂ hf₂ Q₂ w (t (τ.symm w)))
        (fun _ _ _ _ _ => Commute.all _ _) = 1
      rw [Finset.noncommProd_eq_prod, ← he]
      exact h
    have hd := (boundaryInertiaMap_eq_one_iff M₂ j₂ hj₂ hf₂ Q₂ _).mp hmap
    intro v w
    simpa only [τ.symm_apply_apply] using hd (τ v) (τ w)
  let v₀ : M₁.openBoundaryPlaces j₁ := Classical.choice inferInstance
  exact exists_common_padic_unit_of_full_roots_boundary_relations K K p v₀
    b c hb hc hs ht α hrange

end AnabelianGeometry.CuspidalInertia
