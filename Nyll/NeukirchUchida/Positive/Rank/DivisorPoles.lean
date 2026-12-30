/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorTower
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic

/-! # Algebraic constants detected by poles at divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve IsLocalRing

variable {K : Type*} [Field K] (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.EssFiniteType k K]

omit [Finite k] in
/-- Relative to an arbitrary coefficient field, one can give a
transcendental function a pole and keep all coefficients regular.
Use the function itself as the relative curve coordinate. -/
theorem exists_relative_divisorial_pole {x : K} (hx : Transcendental k x) :
    ∃ V : ValuationSubring K, IsDivisorial k V ∧ (∀ c, algebraMap k K c ∈ V) ∧ x ∉ V := by
  classical
  obtain ⟨F, hf, hd, a, ha, hm, hX⟩ := exists_curve_parameter hx
  let w := RationalFunctionField.placeInfty F
  obtain ⟨V, hv⟩ := Horizontal.prolong (A := K) w.toValuationSubring
  have hn : x ∉ V := by
    intro h
    rw [← hX, ← ValuationSubring.mem_comap, hv] at h
    have ho := w.ord_nonneg_of_mem h
    change 0 ≤ (RationalFunctionField.placeInfty F).ord RatFunc.X at ho
    rw [RationalFunctionField.ord_placeInfty_X] at ho
    exact (by decide : ¬ 0 ≤ (-1 : ℤ)) ho
  have hc (c : F) : algebraMap F K c ∈ V := by
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ← ValuationSubring.mem_comap, hv]
    exact w.algebraMap_mem' c
  have hV : V ≠ ⊤ := fun h ↦ hn (h.symm ▸ ValuationSubring.mem_top x)
  have := FunctionField.FiniteDimensional.adjoin_algebraMap_X (F := F) (K := K)
  obtain ⟨v, rfl⟩ : ∃ v : Place F K, v.toValuationSubring = V :=
    ⟨⟨V, hc, hV, ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin
      (K := F) (algebraMap (RatFunc F) K RatFunc.X) V hc hV⟩, rfl⟩
  have hr := instIsCurveOverRatFunc F
  have : Module.Finite F (v.restrict (RatFunc F)).ResidueField := hr.finiteResidue _
  have : Module.Finite (v.restrict (RatFunc F)).ResidueField v.ResidueField :=
    Place.finite_residueField_of_finiteDimensional v
  have : Module.Finite F v.ResidueField :=
    Module.Finite.trans (v.restrict (RatFunc F)).ResidueField v.ResidueField
  let _ : Algebra k v.ResidueField :=
    ((algebraMap F v.ResidueField).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F v.ResidueField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have he : Algebra.trdeg k v.ResidueField + 1 = Algebra.trdeg k K := by
    rw [← trdeg_add_eq k F, trdeg_eq_zero (R := F), add_zero, hd]
  refine ⟨_, ⟨v.ne_top', inferInstanceAs (Algebra k v.ResidueField),
    Algebra.EssFiniteType.comp k F v.ResidueField, he⟩, ?_, hn⟩
  intro c
  rw [IsScalarTower.algebraMap_apply k F K]
  exact hc _

omit [Finite k] in
/-- Any transcendental function has a pole on a divisor. -/
theorem exists_divisorial_pole {x : K} (hx : Transcendental k x) :
    ∃ V : ValuationSubring K, IsDivisorial k V ∧ x ∉ V := by
  obtain ⟨V, hv, _, hn⟩ := exists_relative_divisorial_pole k hx
  exact ⟨V, hv, hn⟩

variable {A : Type*} [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]
    [Algebra k A] [IsScalarTower k K A]

include K in
/-- A transcendental element at any algebraic level has a pole
over a divisor of the original field. -/
theorem divisorial_pole_in_closure {x : A} (hx : Transcendental k x) :
    ∃ U : ValuationSubring A, IsDivisorial k (U.comap (algebraMap K A)) ∧ x ∉ U := by
  let D := IntermediateField.adjoin K ({x} : Set A)
  have : FiniteDimensional K D := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : IsScalarTower k D A := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K D, ← IsScalarTower.algebraMap_apply K D A,
      IsScalarTower.algebraMap_apply k K A]
  let y : D := ⟨x, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hy : Transcendental k y :=
    (transcendental_algebraMap_iff (algebraMap D A).injective).mp hx
  obtain ⟨V, hv, hn⟩ := exists_divisorial_pole k hy
  obtain ⟨U, hU⟩ := Horizontal.prolong (A := A) V
  refine ⟨U, (divisorial_iff_level (D := D) k).mpr (by rwa [hU]), fun h ↦ hn ?_⟩
  rw [← hU]
  exact h

include K in
/-- The elements integral at every lifted divisor are exactly the
algebraic constants. -/
theorem algebraic_iff_divisors (x : A) :
    IsAlgebraic k x ↔ ∀ U : ValuationSubring A,
      IsDivisorial k (U.comap (algebraMap K A)) → x ∈ U := by
  refine ⟨fun hx U _ ↦ ?_, fun h ↦ ?_⟩
  · let D := IntermediateField.adjoin k ({x} : Set A)
    have : FiniteDimensional k D := IntermediateField.adjoin.finiteDimensional hx.isIntegral
    have : Finite D := Module.finite_of_finite k
    have := trivial_on_finite D U
    let y : D := ⟨x, IntermediateField.mem_adjoin_simple_self _ _⟩
    exact (U.valuation_le_one_iff _).mp (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ y)
  by_contra hn
  obtain ⟨U, hu, hx⟩ := divisorial_pole_in_closure (K := K) k hn
  exact hx (h U hu)

end Nyll.NeukirchUchida.Positive
