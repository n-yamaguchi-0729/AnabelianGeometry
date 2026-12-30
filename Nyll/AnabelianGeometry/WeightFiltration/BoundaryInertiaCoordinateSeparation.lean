/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaRelations

/-!
# Separation of actual boundary inertia coordinates

Two boundary points suffice for injectivity of each roots coordinate.
Three suffice to separate the images of distinct coordinates. These
statements concern the actual boundary maps, not an auxiliary module.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

variable
    {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [IsCurveOver K F]
    (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    [Algebra K Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    [hfin : Finite (M.openBoundaryPlaces j)]

omit hfin [IsCurveOver K F] [CompactSpace X] [Algebra K Ω]
  [∀ p : M.openBoundaryPlaces j, IsScalarTower K p.val.toValuationSubring Ω] in
/-- The actual product map on a single coordinate. -/
theorem boundaryInertiaMap_mulSingle
    [Fintype (M.openBoundaryPlaces j)]
    [DecidableEq (M.openBoundaryPlaces j)]
    (p : M.openBoundaryPlaces j)
    (t : (primeToRootsSystem K K).inverseLimit) :
    boundaryInertiaMap M j hj hfield Q (Pi.mulSingle p t) =
      boundaryPlaceInertiaHom M j hj hfield Q p t := by
  classical
  change MonoidHom.noncommPiCoprod
    (fun p => (boundaryPlaceInertiaHom M j hj hfield Q p).toMonoidHom)
    (fun _ _ _ _ _ => Commute.all _ _) (Pi.mulSingle p t) = _
  exact MonoidHom.noncommPiCoprod_mulSingle
    (fun p => (boundaryPlaceInertiaHom M j hj hfield Q p).toMonoidHom) p t

include hfin in
/-- A second boundary point makes this actual coordinate injective. -/
theorem boundaryPlaceInertiaHom_injective_of_ne
    (p q : M.openBoundaryPlaces j) (hpq : p ≠ q) :
    Function.Injective (boundaryPlaceInertiaHom M j hj hfield Q p) := by
  classical
  intro x y hxy
  let := Fintype.ofFinite (M.openBoundaryPlaces j)
  have ht :
      boundaryInertiaMap M j hj hfield Q
        (Pi.mulSingle p (x / y)) = 1 := by
    rw [boundaryInertiaMap_mulSingle M j hj hfield Q, map_div]
    exact div_eq_one.mpr hxy
  have hc :=
    (boundaryInertiaMap_eq_one_iff M j hj hfield Q _).mp ht p q
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hpq.symm] at hc
  exact div_eq_one.mp hc

include hfin in
/-- Every coordinate is injective when there are at least two places. -/
theorem boundaryPlaceInertiaHom_injective
    [Nontrivial (M.openBoundaryPlaces j)]
    (p : M.openBoundaryPlaces j) :
    Function.Injective (boundaryPlaceInertiaHom M j hj hfield Q p) := by
  obtain ⟨q, hqp⟩ := exists_ne p
  exact boundaryPlaceInertiaHom_injective_of_ne
    M j hj hfield Q p q hqp.symm

private theorem singleCoordinate_injective_of_diagonal_kernel
    {P T A : Type*} [DecidableEq P] [Group T] [Group A]
    (d : (P → T) →* A) (hdiag : ∀ t, d t = 1 → ∀ p q, t p = t q)
    (b : T) (hb : b ^ 2 ≠ 1) :
    Function.Injective (fun p : P => d (Pi.mulSingle p b)) := by
  intro p q hpq
  by_contra hne
  have hpq' : p ≠ q := hne
  let a : P → T := Pi.mulSingle p b
  let c : P → T := Pi.mulSingle q b
  have hz : d (a / c) = 1 := (map_div d a c).trans (div_eq_one.mpr hpq)
  have hv := hdiag (a / c) hz p q
  have hinv : b = b⁻¹ := by
    simpa only [a, c, Pi.div_apply, Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (M := fun _ => T) hpq' b,
      Pi.mulSingle_eq_of_ne (M := fun _ => T) hpq'.symm b, div_one, one_div] using hv
  apply hb
  rw [pow_two]
  exact (congrArg (b * ·) hinv).trans (mul_inv_cancel b)

include hfin in
/-- An element whose square is nontrivial has distinct images at distinct
boundary places. The same parameter distinguishes even two places. -/
theorem boundaryPlaceInertiaHom_injective_at_parameter
    (b : (primeToRootsSystem K K).inverseLimit) (hb : b ^ 2 ≠ 1) :
    Function.Injective (fun p => boundaryPlaceInertiaHom M j hj hfield Q p b) := by
  classical
  let := Fintype.ofFinite (M.openBoundaryPlaces j)
  let d := boundaryInertiaMap M j hj hfield Q
  have hi := singleCoordinate_injective_of_diagonal_kernel d.toMonoidHom
    (fun t => (boundaryInertiaMap_eq_one_iff M j hj hfield Q t).mp) b hb
  intro p q hpq
  apply hi
  exact (boundaryInertiaMap_mulSingle M j hj hfield Q p b).trans
    (hpq.trans (boundaryInertiaMap_mulSingle M j hj hfield Q q b).symm)

include hfin in
/-- Distinct actual coordinates meet only at one if a third place exists. -/
theorem boundaryPlaceInertiaHom_eq_of_third
    (p q r : M.openBoundaryPlaces j)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (x y : (primeToRootsSystem K K).inverseLimit)
    (hxy :
      boundaryPlaceInertiaHom M j hj hfield Q p x =
        boundaryPlaceInertiaHom M j hj hfield Q q y) :
    x = 1 ∧ y = 1 := by
  classical
  let := Fintype.ofFinite (M.openBoundaryPlaces j)
  let t : M.openBoundaryPlaces j →
      (primeToRootsSystem K K).inverseLimit :=
    Pi.mulSingle p x / Pi.mulSingle q y
  have ht : boundaryInertiaMap M j hj hfield Q t = 1 := by
    dsimp [t]
    rw [map_div, boundaryInertiaMap_mulSingle M j hj hfield Q,
      boundaryInertiaMap_mulSingle M j hj hfield Q]
    exact div_eq_one.mpr hxy
  have hc :=
    (boundaryInertiaMap_eq_one_iff M j hj hfield Q t).mp ht
  have hr : t r = 1 := by
    dsimp only [t, Pi.div_apply]
    rw [Pi.mulSingle_eq_of_ne hpr.symm, Pi.mulSingle_eq_of_ne hqr.symm, div_one]
  have hx := (hc p r).trans hr
  have hy := (hc q r).trans hr
  dsimp only [t, Pi.div_apply] at hx hy
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hpq, div_one] at hx
  rw [Pi.mulSingle_eq_of_ne hpq.symm, Pi.mulSingle_eq_same, one_div, inv_eq_one] at hy
  exact ⟨hx, hy⟩

include hfin in
/-- The two actual coordinate ranges have trivial intersection. -/
theorem boundaryPlaceInertiaHom_range_inf_eq_bot
    (p q r : M.openBoundaryPlaces j)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (boundaryPlaceInertiaHom M j hj hfield Q p).toMonoidHom.range ⊓
      (boundaryPlaceInertiaHom M j hj hfield Q q).toMonoidHom.range = ⊥ := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x, hx⟩ := hz.1
    obtain ⟨y, hy⟩ := hz.2
    have hxy := boundaryPlaceInertiaHom_eq_of_third
      M j hj hfield Q p q r hpq hpr hqr x y (hx.trans hy.symm)
    have hz1 : z = 1 := by
      rw [← hx, hxy.1, map_one]
    exact hz1
  · exact bot_le

end AnabelianGeometry.WeightFiltration
