/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundarySeparation
public import Nyll.ProCGroups.Abelian.AbelianProPModule
public import Nyll.ProCGroups.Completion.CanonicalPeripheralParameter
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Independent scaled classes at a proper subset of the actual primary boundary -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Completion

open AlgebraicGeometry CategoryTheory AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

local instance primaryBoundaryClassAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]

include hj hfield in
/-- Nonzero classes on any proper subset of the actual geometric boundary
are linearly independent in the geometric pro-p abelianization. -/
theorem primary_boundary_linearCombination_injective
    (p : ℕ) [Fact p.Prime] {T : Type*} [Finite T]
    (f : T ↪ M.openBoundaryPlaces j) (v₀ : M.openBoundaryPlaces j)
    (hv₀ : v₀ ∉ Set.range f) :
    let G := Aut (AlgebraicGeometry.FiniteEtale.fiber (X.genericExtensionMorphism Ω))
    let A := AbelianProPQuotient p G
    ∀ (x : T → A) (_hx : ∀ t, x t ≠ 1)
      (_hline : ∀ t, x t ∈ (primaryQuotientMap p
        (boundaryPlaceInertiaHom M j hj hfield Q (f t))).toMonoidHom.range),
      Function.Injective (Finsupp.linearCombination ℤ_[p] (fun t => Additive.ofMul (x t))) := by
  classical
  intro G A x hx hline
  let S := M.openBoundaryPlaces j
  let : Fintype T := Fintype.ofFinite T
  let : Fintype S := (M.openBoundaryPlaces_finite j).fintype
  let R := (primeToRootsSystem K K).inverseLimit
  let N := proCResidualCore (FiniteGroupClass.pGroup p) R
  let b (v : S) := boundaryPlaceInertiaHom M j hj hfield Q v
  let β (v : S) : (R ⧸ N) →ₜ* A := primaryQuotientMap p (b v)
  obtain ⟨e⟩ := exists_primaryRoots_padic_equiv K K p
  let b₀ (v : S) := (β v).comp (ContinuousMonoidHom.ofClass e)
  have hdiag (a : S → ℤ_[p]) (ha : (∏ v, b₀ v (Multiplicative.ofAdd (a v))) = 1) :
      ∀ v w, a v = a w := by
    have hrel (s : S → R) (hs : (∏ v, b v (s v)) = 1) : ∀ v w, s v = s w := by
      apply (boundaryInertiaMap_eq_one_iff M j hj hfield Q s).mp
      change Finset.univ.noncommProd (fun v => b v (s v))
        (fun _ _ _ _ _ => Commute.all _ _) = 1
      rw [Finset.noncommProd_eq_prod]
      exact hs
    have h := primaryQuotient_boundary_relation_is_diagonal p b hrel
      (fun v => e (Multiplicative.ofAdd (a v))) ha
    intro v w
    exact Multiplicative.ofAdd.injective (e.injective (h v w))
  have hsurj (t : T) : ∃ a : ℤ_[p], b₀ (f t) (Multiplicative.ofAdd a) = x t := by
    obtain ⟨u, hu⟩ := hline t
    exact ⟨(e.symm u).toAdd, (congrArg (β (f t)) (e.apply_symm_apply u)).trans hu⟩
  choose a ha using hsurj
  have ha0 (t : T) : a t ≠ 0 := by
    intro h
    apply hx t
    rw [← ha t, h]
    exact map_one (b₀ (f t))
  apply (LinearMap.ker_eq_bot (f := Finsupp.linearCombination ℤ_[p]
    (fun t => Additive.ofMul (x t)))).mp
  apply le_bot_iff.mp
  intro u hu
  have hu0 : Finsupp.linearCombination ℤ_[p] (fun t => Additive.ofMul (x t)) u = 0 := hu
  let c : S → ℤ_[p] := Function.extend f (fun t => u t * a t) (fun _ => 0)
  have hc (t : T) : c (f t) = u t * a t := f.injective.extend_apply _ _ t
  have hc0 (v : S) (hv : v ∉ Set.range f) : c v = 0 := Function.extend_apply' _ _ _ hv
  have hsum : (∑ v : S, Additive.ofMul (b₀ v (Multiplicative.ofAdd (c v)))) =
      ∑ t : T, u t • Additive.ofMul (x t) := by
    let g (v : S) := Additive.ofMul (b₀ v (Multiplicative.ofAdd (c v)))
    have hsupport : (∑ v : S, g v) = ∑ v ∈ Finset.univ.image f, g v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      have hn : v ∉ Set.range f := fun ⟨t, ht⟩ => hv (Finset.mem_image.mpr
        ⟨t, Finset.mem_univ t, ht⟩)
      change Additive.ofMul (b₀ v (Multiplicative.ofAdd (c v))) = 0
      rw [hc0 v hn]
      exact map_one (b₀ v)
    change (∑ v : S, g v) = _
    rw [hsupport, Finset.sum_image (fun t _ s _ hs => f.injective hs)]
    apply Finset.sum_congr rfl
    intro t _
    change Additive.ofMul (b₀ (f t) (Multiplicative.ofAdd (c (f t)))) = _
    rw [hc, continuousHom_padicScalar_eq_padicPower p
      (AbelianProPQuotient.hasOpenNormalBasisInClass p G), ha t]
    rfl
  have hprod : (∏ v : S, b₀ v (Multiplicative.ofAdd (c v))) = 1 := by
    apply Additive.ofMul.injective
    rw [ofMul_prod, hsum]
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype u (fun (t : T) (d : ℤ_[p]) => d • Additive.ofMul (x t))
        (fun t => zero_smul ℤ_[p] (Additive.ofMul (x t)))] at hu0
    exact hu0
  change u = 0
  apply Finsupp.ext
  intro t
  have ht := hdiag c hprod (f t) v₀
  rw [hc t, hc0 v₀ hv₀] at ht
  exact (mul_eq_zero.mp ht).resolve_right (ha0 t)

end AnabelianGeometry.WeightFiltration
