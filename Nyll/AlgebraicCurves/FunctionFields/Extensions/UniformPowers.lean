/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteCurveProjections
public import Nyll.AlgebraicCurves.Divisors.Degree.PowersInLinearSystems

/-! # Uniform bounds for powers in quotients of finite-dimensional spaces -/

public section

universe u

open IntermediateField

namespace AlgebraicCurve

variable {k : Type u} {F : Type*} [Field k] [Field F] [Algebra k F]
    [PerfectField k] [Algebra.EssFiniteType k F]

/-- Over arbitrary perfect constants, the nonconstant quotients of
elements of a fixed finite-dimensional space have uniformly bounded
root depth. The bound holds in every transcendence degree. -/
theorem uniform_power_bound {W : Submodule k F} (hW : W.FG) :
    ∃ M : ℕ, ∀ {n : ℕ} {z y : F}, Transcendental k z → y ≠ 0 →
      y ∈ W → z ^ n * y ∈ W → n ≤ M := by
  obtain ⟨S, hs, hc, ht⟩ := exists_finite_curve_projections k F
  have : Finite S := Set.finite_coe_iff.mpr hs
  have h (E : S) : ∃ D : Divisor E.val F, W ≤ (LSpace D).restrictScalars k := by
    have := hc E E.property
    obtain ⟨s, he⟩ := hW
    obtain ⟨D, hd⟩ := exists_lSpace_containing_finset E.val s
    refine ⟨D, ?_⟩
    rw [← he]
    exact Submodule.span_le.mpr (fun x hx ↦ hd x hx)
  choose D hD using h
  obtain ⟨M, hM⟩ := (Set.finite_range fun E : S ↦ (D E).degree.toNat).bddAbove
  refine ⟨M, ?_⟩
  intro n z y hz hy hy' hp
  obtain ⟨E, hE, he⟩ := ht z hz
  have := hc E hE
  have := Algebra.EssFiniteType.of_comp k E F
  let T : S := ⟨E, hE⟩
  have hb := power_le_degree_of_mem_lSpace (D := D T) (n := n) he hy (hD T hy') (hD T hp)
  refine le_trans ?_ (hM (Set.mem_range_self T))
  omega

end AlgebraicCurve
