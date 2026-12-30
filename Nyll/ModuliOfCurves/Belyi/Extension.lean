/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Equation
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Extending a lift across the punctures

The image of the coordinate satisfies the monic equation of a fiber. It is
therefore polynomial, and comparison of degrees makes it affine linear.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K : Type*} [Field K] {p : K[X]}

private theorem closedInCoords (hp : p.natDegree ≠ 0) :
    IsIntegrallyClosedIn K[X] (Coords p) := by
  let M := Submonoid.powers (p * (p - 1))
  let D := FractionRing K[X]
  let i : Coords p →ₐ[K[X]] D :=
    IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId K[X] D) fun y =>
      IsLocalization.map_units D
        ⟨y.val, powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero hp) y.property⟩
  refine i.isIntegrallyClosedIn ?_ ((isIntegrallyClosed_iff_isIntegrallyClosedIn D).mp
    inferInstance)
  apply (IsLocalization.injective_iff_map_algebraMap_eq M i.toRingHom).mpr
  intro x y
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, i.commutes, i.commutes,
    (IsFractionRing.injective K[X] D).eq_iff]
  exact (res_injective hp).eq_iff

theorem polynomial_lift (hp : p.natDegree ≠ 0) (σ : K →+* K) (y : Coords p)
    (hy : (p.map σ).eval₂ (constants p) y = res p p) :
    ∃ u : K[X], res p u = y ∧ u.natDegree = 1 := by
  have hd : (p.map σ).natDegree ≠ 0 := by rw [natDegree_map]; exact hp
  have hi : IsIntegral K[X] y := by
    refine ⟨equation C (p.map σ) p, monic_equation hd C p, ?_⟩
    rw [equation_root_iff hd]
    exact hy
  have := closedInCoords hp
  obtain ⟨u, hu⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
  change res p u = y at hu
  have he : (p.map σ).comp u = p := by
    apply res_injective hp
    rwa [comp, hom_eval₂, hu]
  refine ⟨u, hu, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) ?_⟩
  have he' := congrArg natDegree he
  rw [mul_one]
  rwa [natDegree_comp, natDegree_map] at he'

/-- A semilinear lift over the punctured line extends to a degree-one polynomial. -/
theorem affine_lift (hp : p.natDegree ≠ 0) (σ : K →+* K) (f : Coords p →+* Coords p)
    (hc : ∀ a, f (constants p a) = constants p (σ a))
    (ht : f (res p p) = res p p) :
    ∃ u : K[X], res p u = f (variableX p) ∧ u.natDegree = 1 := by
  refine polynomial_lift hp σ _ ?_
  have hσ : f.comp (constants p) = (constants p).comp σ := RingHom.ext hc
  rw [eval₂_map, ← hσ, ← hom_eval₂, eval_res, ht]

end Nyll.ModuliOfCurves.Belyi
