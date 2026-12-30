/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.SquareSystem
public import Nyll.NeukirchUchida.Horizontal.CurveDimension
public import Nyll.NeukirchUchida.Horizontal.CurveBounds
public import Nyll.NeukirchUchida.Horizontal.CurveEvaluation
public import Nyll.AlgebraicCurves.Divisors.Degree.DegZeroOrdEqMulDvdOrd
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPlaceRatFuncTower

/-!
# Uniform linear systems for unramified square classes on a curve

For each radicand with even orders, twist a sufficiently large divisor by
half its principal divisor. The resulting space has the same dimension for
all radicands, and its products all lie in the space of twice the initial
divisor. Finitely many evaluations and the tangent bound give the required
linear systems.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open AlgebraicCurve

variable (k F : Type*) [Field k] [Field F] [Algebra k F] [CharZero k] [IsAlgClosed k]
    [Algebra.EssFiniteType k F] [IsCurveOver k F]

private theorem curve_genus : StichtenothGenusExists k F := by
  obtain ⟨_, _, _, _⟩ := IsCurveOver.exists_separating_ratFunc_algebra (K := k) (F := F)
  obtain ⟨v⟩ := RationalFunctionField.nonempty_place_of_ratFunc_tower k F
  exact stichtenothGenusExists_of_isCurveOver
    (constantsAreBase_of_deg_eq_one v (IsCurveOver.deg_eq_one_of_isAlgClosed v))

/-- A single finite-dimensional space and a single finite set of evaluations
work for all radicands of even divisor. -/
theorem exists_curve_square_system :
    ∃ (r : ℕ) (V : Submodule k F) (s : Finset (V →ₗ[k] k)),
      0 < r ∧ FiniteDimensional k V ∧ (∀ x : V, (∀ l ∈ s, l x = 0) → x = 0) ∧
        ∀ a : F, a ≠ 0 → (∀ v : Place k F, Even (v.ord a)) →
          Nonempty (SquareSystem r V s a) := by
  have h := curve_genus k F
  have : Nonempty (Place k F) := h.1
  have : FiniteDimensional k (LSpace (0 : Divisor k F)) := h.2.1
  obtain ⟨D, r, hr, hd⟩ := uniform_section_degree h
  have hv := finiteDimensional_lSpace (D + D)
  obtain ⟨s, hs, hs'⟩ := finite_evaluations (D + D)
  refine ⟨r, LSpace (D + D), s, hr, hv, hs, fun a ha he ↦ ?_⟩
  obtain ⟨P, hp⟩ := Divisor.exists_degZero_ord_eq_mul_of_dvd_ord
    (by decide : (2 : ℕ) ≠ 0) ha (K := k) (fun v ↦ (he v).two_dvd)
  let E := D + P.val
  have hdeg : E.degree = D.degree := by
    rw [show E = D + P.val from rfl, map_add, Divisor.mem_degZero.mp P.property, add_zero]
  have ht (v : Place k F) : v.ord a + (D + D) v = E v + E v := by
    simp only [E, add_apply, hp v, Nat.cast_ofNat]
    omega
  obtain ⟨hdim, hfree⟩ := hd E hdeg
  exact ⟨⟨LSpace E, finiteDimensional_lSpace E, hdim, section_product ha ht,
    fun l hl ↦ factor_section_evaluation _ l (hs' l hl), section_tangent ha ht hfree⟩⟩

end Nyll.NeukirchUchida.Horizontal
