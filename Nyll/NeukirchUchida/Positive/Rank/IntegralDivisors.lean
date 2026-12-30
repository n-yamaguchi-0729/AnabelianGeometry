/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorTower
public import Nyll.NeukirchUchida.Positive.Rank.AvoidFlags
public import Nyll.NeukirchUchida.Positive.Aperiodic

/-! # Avoiding finitely many poles on the space of divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve IsLocalRing IntermediateField

variable {K A : Type*} [Field K] [Field A] (k : Type*) [Field k] [Finite k]
    [Algebra k K] [Algebra.EssFiniteType k K] [Infinite K]

/-- Every finite collection of rational functions is regular at a
common divisor of a positive-dimensional function field. -/
theorem integral_divisor (s : Set K) (hs : s.Finite) :
    ∃ V : ValuationSubring K, IsDivisorial k V ∧ s ⊆ V := by
  obtain ⟨x, hx⟩ := Aperiodic.exists_of_infinite k K 2
  obtain ⟨F, hf, hd, _, _, _, _⟩ := exists_curve_parameter (hx.transcendental k)
  obtain ⟨v, hv, hs'⟩ := place_avoiding F hs
  let R := v.ResidueField
  let _ : Algebra k R := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have he : Algebra.trdeg k R + 1 = Algebra.trdeg k K := by
    rw [← trdeg_add_eq k F, trdeg_eq_zero (R := F), add_zero, hd]
  exact ⟨v.toValuationSubring, ⟨v.ne_top', inferInstanceAs (Algebra k R),
    Algebra.EssFiniteType.comp k F R, he⟩, hs'⟩

variable [Algebra K A] [Algebra.IsAlgebraic K A]

/-- Every finite collection in the algebraic closure is regular
at a common prolongation of a ground-field divisor. -/
theorem integral_divisor_above (s : Set A) (hs : s.Finite) :
    ∃ U : ValuationSubring A, IsDivisorial k (U.comap (algebraMap K A)) ∧ s ⊆ U := by
  let D := adjoin K s
  have : Finite s := hs.to_subtype
  have : FiniteDimensional K D := finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  let _ : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : Infinite D := Infinite.of_injective _ (algebraMap K D).injective
  obtain ⟨V, hv, hV⟩ := integral_divisor k _ (hs.preimage (algebraMap D A).injective.injOn)
  obtain ⟨U, hu⟩ := Horizontal.prolong (A := A) V
  refine ⟨U, (divisorial_iff_level (D := D) k).mpr (by rwa [hu]), ?_⟩
  intro x hx
  let y : D := ⟨x, subset_adjoin _ _ hx⟩
  have hy : y ∈ V := hV (show y ∈ (algebraMap D A) ⁻¹' s from hx)
  rw [← hu] at hy
  exact hy

end Nyll.NeukirchUchida.Positive
