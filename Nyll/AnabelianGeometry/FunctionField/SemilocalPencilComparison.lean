/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilocalMinimalPencils
public import Nyll.AnabelianGeometry.FunctionField.ThreePointPencilComparison
public import Nyll.AlgebraicCurves.FunctionFields.Constants.SemilocalUnits

/-!
# Actual affine pencils of semilocal units

When two original semilocal units are in one affine pencil, their images lie
in one affine pencil as well. This follows from the original place orders,
the semilocal minimality theorem, and the existing dimension-two calculation.
The constant map is constructed from the same group equivalence. Principal-unit
preservation gives the actual coefficient equations at each boundary place.
No additivity on constants or equality of affine coefficients is assumed here.
-/

@[expose] public section

open AlgebraicCurve Module

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]
  [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K₂]

/-- The images of two actual semilocal units in an affine minimal pencil lie
in the corresponding target pencil. The coefficients are obtained from the
existing two-dimensional linear-algebra theorem. -/
theorem exists_affine_semilocalUnits_map
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    [FiniteDimensional K₂ (LSpace (0 : Divisor K₂ F₂))]
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂)) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (x y : semilocalUnits (S : Set (Place K F)))
    (hx : IsMinimal (K := K) (x.val : F)) (a b : K)
    (hxy : (y.val : F) = algebraMap K F a * (x.val : F) + algebraMap K F b) :
    ∃ A B : K₂, ((e y).val : F₂) =
      algebraMap K₂ F₂ A * ((e x).val : F₂) + algebraMap K₂ F₂ B := by
  have hx₂ := isMinimal_semilocalUnits_map hC hC₂ S S₂ hS₂ e v hord hx
  have hnc₂ := hx₂.not_constant hC₂
  obtain ⟨D₂, hD₂, hell₂⟩ := hx₂
  obtain ⟨D, hD, -⟩ := hx
  have hy : (y.val : F) ∈ LSpace D := by
    rw [hxy]
    have hax := (LSpace D).smul_mem a (mem_lSpace_pole_divisor hD)
    rw [Algebra.smul_def] at hax
    exact (LSpace D).add_mem hax
      (lSpace_mono (pole_divisor_nonneg hD) (algebraMap_mem_lSpace_zero b))
  have hybound : ∀ P, -D P ≤ P.ord (y.val : F) :=
    (mem_lSpace_iff_ord.mp hy).resolve_left y.val.ne_zero
  have hy₂ : ((e y).val : F₂) ∈ LSpace D₂ := by
    apply mem_lSpace_iff_ord.mpr
    right
    intro Q
    obtain ⟨P, rfl⟩ := v.surjective Q
    have hDmatch : D₂ (v P) = D P := by rw [hD₂, hord, hD]
    rw [hDmatch, hord]
    exact hybound P
  have h1 : (1 : F₂) ∈ LSpace D₂ := by
    simpa only [map_one] using
      lSpace_mono (pole_divisor_nonneg hD₂) (algebraMap_mem_lSpace_zero (1 : K₂))
  exact exists_affine_of_mem_lSpace_ell_eq_two D₂ hell₂ h1
    (mem_lSpace_pole_divisor hD₂) hnc₂ hy₂

/-- The actual boundary values impose the affine coefficient equations using
the common constant multiplicative equivalence derived from the original
semilocal-unit map. Principal-unit preservation suffices to obtain every
nonzero residue-value comparison used in these equations. -/
theorem exists_affine_semilocalUnits_map_with_boundary_values
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    [FiniteDimensional K₂ (LSpace (0 : Divisor K₂ F₂))]
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂)) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1)
    (x y : semilocalUnits (S : Set (Place K F)))
    (hx : IsMinimal (K := K) (x.val : F)) (a b : K)
    (hxy : (y.val : F) = algebraMap K F a * (x.val : F) + algebraMap K F b) :
    ∃ A B : K₂,
      ((e y).val : F₂) =
        algebraMap K₂ F₂ A * ((e x).val : F₂) + algebraMap K₂ F₂ B ∧
      ∀ P ∈ S, ∀ c d : Kˣ,
        P.HasValue (x.val : F) (c : K) → P.HasValue (y.val : F) (d : K) →
        (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
          (S₂ : Set (Place K₂ F₂)) e v hord d : K₂) =
          A * (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
            (S₂ : Set (Place K₂ F₂)) e v hord c : K₂) + B := by
  obtain ⟨A, B, hexpr⟩ :=
    exists_affine_semilocalUnits_map hC hC₂ S S₂ hS₂ e v hord x y hx a b hxy
  refine ⟨A, B, hexpr, ?_⟩
  intro P hP c d hxc hyd
  have hxc₂ := hasValue_semilocalUnits_map_of_principalUnits hC hC₂
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord P (hunit P hP) x c hxc
  have hyd₂ := hasValue_semilocalUnits_map_of_principalUnits hC hC₂
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord P (hunit P hP) y d hyd
  have htarget := (((v P).hasValue_algebraMap A).mul hxc₂).add
    ((v P).hasValue_algebraMap B)
  rw [← hexpr] at htarget
  exact hyd₂.unique htarget

end AnabelianGeometry.FunctionField
