/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusReachedAtEq

/-!
# Uniformly base-point-free divisors

Once degree minus dimension reaches its maximum at a divisor, every divisor
of sufficiently large degree can be translated above it. Comparing the
dimensions before and after subtracting a single point gives a common
degree where all the section spaces are base-point-free.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open AlgebraicCurve
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve (lSpaceShiftEquiv)

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsCurveOver k F]

private theorem large_degree_formula [Nonempty (Place k F)]
    [FiniteDimensional k ↥(LSpace (0 : Divisor k F))]
    {γ : ℤ} {D₀ : Divisor k F} (h : RiemannGenusReachedAt γ D₀)
    (D : Divisor k F) (hd : D₀.degree + γ ≤ D.degree) :
    D.degree - (ell D : ℤ) = γ - 1 := by
  have hne : LSpace (D - D₀) ≠ ⊥ := by
    intro hbot
    have he : ell (D - D₀) = 0 := by unfold ell; rw [hbot, finrank_bot]
    have hl := h.isMax (D - D₀)
    rw [map_sub] at hl
    omega
  obtain ⟨f, hf, hf₀⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨P, hP, hp⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf₀
  have hle : D₀ ≤ D + P := by
    intro v
    have ho := (mem_lSpace_iff_ord.mp hf).resolve_left hf₀ v
    rw [sub_apply] at ho
    rw [add_apply, hP]
    omega
  have hdim : ell D = ell (D + P) := (lSpaceShiftEquiv D hf₀ hP).finrank_eq
  have he := h.eq_of_ge hle
  rwa [map_add, hp, add_zero, ← hdim] at he

variable [IsAlgClosed k]

/-- All divisors in one fixed degree have the same positive dimension, and
at every point some section attains the order bound. -/
theorem uniform_section_degree (h : StichtenothGenusExists k F) :
    ∃ (D : Divisor k F) (r : ℕ), 0 < r ∧
      ∀ E : Divisor k F, E.degree = D.degree →
        ell E = r ∧ ∀ v : Place k F, ¬ LSpace E ≤ LSpace (E - Finsupp.single v 1) := by
  obtain ⟨hP, hfin, γ, D₀, hγ⟩ := h
  let n := max (D₀.degree + γ + 1) γ
  let D : Divisor k F := Finsupp.single (Classical.choice hP) n
  have hd : D.degree = n := by
    unfold D
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  have hm : D₀.degree + γ + 1 ≤ D.degree := hd.symm ▸ le_max_left _ _
  have hg : γ ≤ D.degree := hd.symm ▸ le_max_right _ _
  have hD := large_degree_formula hγ D (by omega)
  refine ⟨D, ell D, by omega, fun E he ↦ ?_⟩
  have hE := large_degree_formula hγ E (by omega)
  refine ⟨by omega, fun v hle ↦ ?_⟩
  let A := E - Finsupp.single v 1
  have ha : A.degree = E.degree - 1 := by
    unfold A
    rw [map_sub, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one]
  have hA := large_degree_formula hγ A (by omega)
  have : FiniteDimensional k (LSpace A) := finiteDimensional_lSpace A
  have hle' : ell E ≤ ell A :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
  omega

end Nyll.NeukirchUchida.Horizontal
