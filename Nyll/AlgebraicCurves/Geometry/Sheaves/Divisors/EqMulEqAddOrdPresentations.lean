/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Modules.EqMulPresentations
public import Nyll.AlgebraicCurves.Models.LocalGeometry.ClosedPointRangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField

/-! # Reading the divisor from local orders of a presentation -/

@[expose] public section

universe u

open CategoryTheory AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Modules

theorem localPoleWitness {K : Type u} [Field K] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of K)) [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x] :
    let _ := (baseToFunctionField x).toAlgebra
    ∀ [HasPrincipalDivisors K X.functionField] (D : Divisor K X.functionField)
      (v : Place K X.functionField), ∃ (U : X.Opens) (f : X.functionField),
      IsAffineOpen U ∧ Nonempty U ∧ v ∈ placesOf x U ∧
      f ∈ lSpaceOn (placesOf x U) D ∧ f ≠ 0 ∧ v.ord f = -D v := by
  classical
  intro alg principal D v
  choose centre closed ring using exists_closedPoint_range_stalk_eq x
  obtain ⟨π, one⟩ := v.exists_ord_eq_one
  have nz : π ≠ 0 := by
    rintro rfl
    exact zero_ne_one (v.ord_zero.symm.trans one)
  let f := π ^ (-D v)
  have value : v.ord f = -D v := by unfold f; rw [v.ord_zpow, one, mul_one]
  let bad := {w : Place K X.functionField | w.ord f < -D w}
  have finite : bad.Finite := by
    refine (D.support.finite_toSet.union
      (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) f)).subset ?_
    intro w hw
    change w.ord f < -D w at hw
    by_cases h : D w = 0
    · exact Or.inr (show w.ord f ≠ 0 by omega)
    exact Or.inl (Finsupp.mem_support_iff.mpr h)
  let Z := ⋃ w ∈ bad, ({centre w} : Set X)
  have cl : IsClosed Z := finite.isClosed_biUnion fun w _ => closed w
  have mem : centre v ∈ Zᶜ := by
    intro h
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
    obtain ⟨violation, eq⟩ := Set.mem_iUnion.mp hw
    have same : v = w := by
      apply Place.ext
      have e : v.toValuationSubring.toSubring = w.toValuationSubring.toSubring := by
        rw [← ring v, ← ring w, show centre v = centre w from eq]
      exact SetLike.ext fun a => SetLike.ext_iff.mp e a
    subst w
    exact (not_lt_of_ge value.ge) violation
  obtain ⟨_, ⟨U, aff, rfl⟩, here, avoids⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open mem cl.isOpen_compl
  refine ⟨U, f, aff, ⟨⟨_, here⟩⟩, ⟨_, here, closed v, ring v⟩,
    mem_lSpaceOn_iff_ord.mpr ?_, zpow_ne_zero _ nz, value⟩
  rintro w ⟨y, hy, _, range⟩
  have e := eq_of_range_stalk_eq x y (centre w) (range.trans (ring w).symm)
  exact Or.inr (le_of_not_gt fun h => avoids hy
    (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨h, e⟩⟩))

theorem exists_eq_mul_and_eq_add_ord_of_presentations
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x] (M : X.Modules)
    (D D' : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      AlgebraicCurve.Divisor K X.functionField)
    (φ φ' : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField : Type u))
    (hnat : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m)
    (hnat' : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(M, U), φ' V (M.presheaf.map (homOfLE h).op m) = φ' U m)
    (hsmul : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
      φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m)
    (hsmul' : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
      φ' U (a • m) = algebraMap Γ(X, U) X.functionField a * φ' U m)
    (hinj : ∀ U : X.Opens, Nonempty U → Function.Injective (φ U))
    (hinj' : ∀ U : X.Opens, Nonempty U → Function.Injective (φ' U))
    (hrange : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D : Set
            X.functionField))
    (hrange' : let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U →
        Set.range (φ' U) = (AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf x U) D' : Set
            X.functionField))
    (hsec : ∃ (U : X.Opens) (m : Γ(M, U)), m ≠ 0) :
    let _ := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    ∃ g : X.functionField, g ≠ 0 ∧
      (∀ (U : X.Opens) [Nonempty U] (m : Γ(M, U)), φ' U m = g * φ U m) ∧
      (∀ v : AlgebraicCurve.Place K X.functionField, D v = D' v + v.ord g) ∧
      AlgebraicCurve.Divisor.IsPrincipal (D - D') :=
  by
    intro alg
    have : IsCurveOver K X.functionField :=
      isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one x (RingEquiv.refl _) (fun _ => rfl)
    obtain ⟨g, nz, scale⟩ := exists_forall_eq_mul_of_presentations M φ φ' hnat hnat'
      hsmul hsmul' hinj hinj' hsec
    have order (v : Place K X.functionField) : D v = D' v + v.ord g := by
      have bound (U : X.Opens) (aff : IsAffineOpen U) (ne : Nonempty U) (hv : v ∈ placesOf x U)
          (E : Divisor K X.functionField) (ψ : Γ(M, U) →+ (X.functionField : Type u))
          (range : Set.range ψ = (lSpaceOn (placesOf x U) E : Set X.functionField))
          (m : Γ(M, U)) (nonzero : ψ m ≠ 0) : -E v ≤ v.ord (ψ m) := by
        have member : ψ m ∈ Set.range ψ := Set.mem_range_self m
        rw [range] at member
        exact (mem_lSpaceOn_iff_ord.mp member v hv).resolve_left nonzero
      obtain ⟨U, a, aff, ne, hv, ha, na, va⟩ := localPoleWitness x D v
      obtain ⟨m, rfl⟩ := (show a ∈ Set.range (φ U) by rw [hrange U aff ne]; exact ha)
      have nonzero : φ' U m ≠ 0 := by rw [scale]; exact mul_ne_zero nz na
      have first := bound U aff ne hv D' (φ' U) (hrange' U aff ne) m nonzero
      rw [scale, v.ord_mul nz na, va] at first
      obtain ⟨V, b, aff', ne', hv', hb, nb, vb⟩ := localPoleWitness x D' v
      obtain ⟨n, rfl⟩ := (show b ∈ Set.range (φ' V) by rw [hrange' V aff' ne']; exact hb)
      rw [scale] at nb vb
      have nn := right_ne_zero_of_mul nb
      have second := bound V aff' ne' hv' D (φ V) (hrange V aff' ne') n nn
      rw [v.ord_mul nz nn] at vb
      omega
    exact ⟨g, nz, scale, order, g, nz, fun v => by
      rw [sub_apply, order v, add_sub_cancel_left]⟩

end AlgebraicGeometry.Scheme.Modules
