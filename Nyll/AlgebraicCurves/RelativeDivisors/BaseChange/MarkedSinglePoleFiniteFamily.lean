/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusResidue
public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Mathlib.Data.Finset.Lattice.Fold

/-! # A common actual pole bound for finitely many chart functions -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus CategoryTheory

namespace AlgebraicCurves.RelativeDivisors

/-- Every finite family in the actual affine complement of one point is
contained in one Riemann–Roch space supported at the omitted point. The
exponent may be chosen above a prescribed lower bound. -/
theorem exists_common_singlePoleBound_of_affineSections
    {K I : Type u} [Field K] [Finite I] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (a : I → Γ(X, U)) (minimum : ℕ) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ P : Place K X.functionField, (U : Set X) = {pointOfPlace c P}ᶜ →
      ∃ n : ℕ, minimum ≤ n ∧ ∀ i,
        algebraMap Γ(X, U) X.functionField (a i) ∈ LSpace (Finsupp.single P (n : ℤ)) := by
  classical
  intro fieldAlgebra P hOpen
  let : Fintype I := Fintype.ofFinite I
  let f (i : I) := algebraMap Γ(X, U) X.functionField (a i)
  let order (i : I) := (-P.ord (f i)).toNat
  let n := max minimum (Finset.univ.sup order)
  refine ⟨n, le_max_left _ _, fun i => mem_lSpace_iff_ord.mpr ?_⟩
  rcases eq_or_ne (f i) 0 with h0 | _
  · exact Or.inl h0
  right
  intro v
  by_cases h : v = P
  · subst v
    have hN : order i ≤ n :=
      (Finset.le_sup (f := order) (Finset.mem_univ i)).trans (le_max_right _ _)
    have hOrder : -(P.ord (f i)) ≤ (n : ℤ) :=
      (Int.self_le_toNat _).trans (Int.ofNat_le.mpr hN)
    change -(Finsupp.single P (n : ℤ)) P ≤ P.ord (f i)
    rw [Finsupp.single_eq_same]
    omega
  · have hvU : pointOfPlace c v ∈ U := by
      change pointOfPlace c v ∈ (U : Set X)
      rw [hOpen]
      exact fun he => h ((pointOfPlace_injective c) he)
    have hR : f i ∈ (algebraMap Γ(X, U) X.functionField).range := ⟨a i, rfl⟩
    rw [range_algebraMap_functionField_eq_iInf_of_isAffineOpen c U hU] at hR
    have hAt : f i ∈ v.toValuationSubring.toSubring :=
      Subring.mem_iInf.mp (Subring.mem_iInf.mp hR v)
        ⟨pointOfPlace c v, hvU, pointOfPlace_closed c v, pointOfPlace_range_stalk c v⟩
    have hOrd : 0 ≤ v.ord (f i) := v.ord_nonneg_of_mem hAt
    change -(Finsupp.single P (n : ℤ)) v ≤ v.ord (f i)
    simpa only [Finsupp.single_eq_of_ne h, neg_zero] using hOrd

end AlgebraicCurves.RelativeDivisors
