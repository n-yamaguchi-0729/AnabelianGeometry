/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.FiniteField.EllAdicBoundaryFrobenius
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.CoordinateBaseChange
public import Mathlib.RingTheory.Flat.Localization

/-! # Rational boundary coordinates and the coefficient action -/

@[expose] public section

universe u v

open AlgebraicGeometry CategoryTheory AlgebraicCurve EtaleCohomology.Classical
open scoped TensorProduct

namespace AnabelianGeometry.FiniteField

variable {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (M : CurveModel K F)
    {X : Scheme.{u}} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

attribute [local instance] boundaryFintype

local notation "P" => M.openBoundaryPlaces j
local notation "V" => rationalEllAdicCohomology ℓ X 1
local notation "N" => ellAdicBoundarySpace M j ℓ
local notation "R" => rationalEllAdicBoundaryMap M j hj ξ ℓ hℓ

/-- The adic residue map with values in functions on the geometric
boundary, after extending scalars to the adic field. -/
noncomputable def rationalBoundaryCoordinates : V →ₗ[ℚ_[ℓ]] (P → ℚ_[ℓ]) :=
  ((N).coordinatesBaseChange ℚ_[ℓ]).comp R

local notation "B" => rationalBoundaryCoordinates M j hj ξ ℓ hℓ

/-- Pullback from the compactification is the kernel of the actual
coordinates, including when the boundary is empty. -/
theorem range_pullback_eq_ker_coordinates :
    LinearMap.range (rationalEllAdicCohomologyPullback ℓ j 1) = (B).ker := by
  rw [range_rationalEllAdicPullback_eq_ker_boundaryMap M j hj ξ ℓ hℓ]
  have hi := (N).coordinatesBaseChange_injective ℚ_[ℓ]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hi.eq_iff, map_zero]
  rfl

/-- A rational function on the geometric boundary is a residue vector
exactly when the sum of its values is zero. -/
theorem mem_range_coordinates_iff_sum (g : P → ℚ_[ℓ]) :
    g ∈ (B).range ↔ ∑ v, g v = 0 := by
  have hN (f : P → ℤ_[ℓ]) : f ∈ N ↔ ∑ v, f v = 0 := by
    change (∑ v ∈ @Finset.univ P (Fintype.ofFinite P), f v) = 0 ↔ _
    rw [Subsingleton.elim (Fintype.ofFinite P) (boundaryFintype M j)]
  rw [← (N).mem_range_coordinatesBaseChange_iff_sum_eq_zero ℚ_[ℓ] hN]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨R x, rfl⟩
  rintro ⟨z, rfl⟩
  obtain ⟨x, rfl⟩ := rationalEllAdicBoundaryMap_surjective M j hj ξ ℓ hℓ z
  exact ⟨x, rfl⟩

omit [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F] [CompactSpace X] in
/-- The rationalized permutation sends each coordinate to the original
value at the permuted place, times the specified integer. -/
theorem rational_coordinates_permutation
    (e : Equiv.Perm P) (q : ℕ) (z : ℚ_[ℓ] ⊗[ℤ_[ℓ]] N) (v : P) :
    (N).coordinatesBaseChange ℚ_[ℓ]
        (((q • (ellAdicBoundaryPermutation M j ℓ e).toLinearMap).baseChange ℚ_[ℓ]) z) v =
      (q : ℚ_[ℓ]) * (N).coordinatesBaseChange ℚ_[ℓ] z (e v) := by
  induction z using TensorProduct.inductionOn with
  | tmul s f =>
    change (N).coordinatesBaseChange ℚ_[ℓ]
      (s ⊗ₜ[ℤ_[ℓ]] (q • ellAdicBoundaryPermutation M j ℓ e f)) v = _
    rw [Submodule.coordinatesBaseChange_tmul, Submodule.coordinatesBaseChange_tmul]
    change (q • f.val (e v)) • s = (q : ℚ_[ℓ]) * (f.val (e v) • s)
    rw [smul_assoc, nsmul_eq_mul]
  | add z w hz hw =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hz, hw, mul_add]

omit [Algebra.EssFiniteType K F] in
/-- A scalar times a permutation on the rationalized boundary acts
coordinate by coordinate on the original rational residue functions. -/
theorem rationalBoundaryCoordinates_action
    (e : Equiv.Perm P) (q : ℕ) (T : Module.End ℚ_[ℓ] V)
    (h : (R).comp T =
      (((q • (ellAdicBoundaryPermutation M j ℓ e).toLinearMap).baseChange ℚ_[ℓ])).comp R)
    (x : V) (v : P) : B (T x) v = (q : ℚ_[ℓ]) * B x (e v) := by
  change (N).coordinatesBaseChange ℚ_[ℓ] ((R).comp T x) v = _
  rw [h]
  exact rational_coordinates_permutation M j ℓ e q (R x) v

end AnabelianGeometry.FiniteField
