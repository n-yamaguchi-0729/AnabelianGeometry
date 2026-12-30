/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwist
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule

import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedFreeHom
import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivPi
import Nyll.SchemeTheory.RingTheory.Polynomial.MvPolynomialHomogeneous
import Mathlib.Tactic.Choose
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Homogeneous generators for the relations of a graded presentation

Take the polynomial span of all homogeneous relations. Noetherianity selects finitely
many of these very relations. To lift a relation of degree d, project the coefficient
of each generator to the complementary degree in its polynomial ring.
-/

@[expose] public noncomputable section

namespace ProjSpaceCech.GradedModule.Presentation

universe u

open MvPolynomial

variable {R : Type u} [CommRing R] {n : ℕ} {D : GradedModule R n}

local notation "S" => MvPolynomial (Fin (n + 1)) R

private def piece (d : ℤ) : S →ₗ[R] S :=
  if 0 ≤ d then homogeneousComponent d.toNat else 0

private theorem piece_mem (d : ℤ) (c : S) : piece d c ∈ freeGrade R n d := by
  by_cases h : 0 ≤ d
  · rw [freeGrade_of_nonneg R n h, piece, ite_eq_left h]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [piece, ite_eq_right h, LinearMap.zero_apply]
    exact Submodule.zero_mem _

private theorem piece_self {d : ℤ} {g : S} (hg : g ∈ freeGrade R n d) : piece d g = g := by
  by_cases h : 0 ≤ d
  · rw [freeGrade_of_nonneg R n h] at hg
    rw [piece, ite_eq_left h, homogeneousComponent_of_mem hg, ite_eq_left rfl]
  · rw [freeGrade, ite_eq_right h, Submodule.mem_bot] at hg
    rw [hg, map_zero]

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem piece_mul {e : ℤ} {g : S} (hg : g ∈ freeGrade R n e) (d : ℤ) (c : S) :
    piece d (c * g) = piece (d - e) c * g := by
  by_cases he : 0 ≤ e
  · rw [freeGrade_of_nonneg R n he] at hg
    by_cases hd : e ≤ d
    · rw [piece, piece, ite_eq_left (he.trans hd), ite_eq_left (sub_nonneg.mpr hd),
        show d.toNat = e.toNat + (d - e).toNat by omega]
      exact homogeneousComponent_mul_of_isHomogeneous_right hg c _
    · rw [piece, piece, ite_eq_right (show ¬ 0 ≤ d - e by omega), LinearMap.zero_apply, zero_mul]
      by_cases h : 0 ≤ d
      · rw [ite_eq_left h, ← MvPolynomial.decomposition.decompose'_apply]
        exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le
          (𝒜 := homogeneousSubmodule (Fin (n + 1)) R) (a := c) hg (by omega)
      · rw [ite_eq_right h, LinearMap.zero_apply]
  · rw [freeGrade, ite_eq_right he, Submodule.mem_bot] at hg
    rw [hg, mul_zero, map_zero, mul_zero]

variable (σ : Presentation D)

private theorem freeLinear_coordinate (x : σ.ker.M) (c : S) (j : σ.J) :
    freeLinear σ.ker x c j = c * (show S from x j) := by
  let pr := projectSummand (fun k => FD R n (σ.d₀ k)) j
  have coord := LinearMap.congr_fun (pr.map_freeLinear (σ.kerIncl.toLinearMap x)) c
  have inc := LinearMap.congr_fun (σ.kerIncl.map_freeLinear x) c
  refine (congrArg pr.toLinearMap inc).trans (coord.trans ?_)
  change polynomialAction (FD R n (σ.d₀ j)) c (x j) = _
  rw [polynomialAction_FD]; rfl

/-- A finite collection of homogeneous generators of the polynomial span can be used
as the generators of the presentation without introducing any further shifts. -/
private theorem presentation_of_span {J : Type} [Finite J] (v : J → (σ.J → S))
    (e : J → ℤ) (hv : ∀ i, v i ∈ σ.ker.grade (e i))
    (span : ∀ d, ∀ x ∈ σ.ker.grade d, x ∈ Submodule.span S (Set.range v)) :
    IsFG σ.ker := by
  let := Fintype.ofFinite J
  let δ := fun i => -e i
  have generators (i) : v i ∈ σ.ker.grade (-δ i) := by
    dsimp only [δ]
    rw [neg_neg]
    exact hv i
  refine ⟨{ J := J, fJ := inferInstance, d₀ := δ, hom :=
     fromHomogeneousFamily δ σ.ker v generators, surj := ?_ }⟩
  intro d x hx
  have hxv : (show σ.J → S from x) ∈ Submodule.span S (Set.range v) := span d x hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hxv
  let coeffs := fun i => piece (d - e i) (c i)
  refine ⟨coeffs, fun i _ => piece_mem (d - e i) (c i), ?_⟩
  funext j
  have target : x j ∈ freeGrade R n (d + σ.d₀ j) := hx.1 j (Set.mem_univ j)
  have component : ∑ i, c i * v i j = x j := by
    have eq := congrFun hc j
    erw [Finset.sum_apply] at eq
    exact eq
  change (∑ i, (show σ.J → S from freeLinear σ.ker (v i) (coeffs i))) j = x j
  rw [Finset.sum_apply]
  refine Eq.trans ?_ (piece_self target)
  rw [← component, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have member : v i j ∈ freeGrade R n (e i + σ.d₀ j) := (hv i).1 j (Set.mem_univ j)
  erw [freeLinear_coordinate σ, piece_mul member, add_sub_add_right_eq_sub]

/-- A finite presentation has a finitely generated graded kernel over a noetherian base. -/
theorem ker_isFG [IsNoetherianRing R] : IsFG σ.ker := by
  classical
  have : IsNoetherianRing S := MvPolynomial.isNoetherianRing
  let H : Set (σ.J → S) := {x | ∃ d, x ∈ σ.ker.grade d}
  obtain ⟨t, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset H).mp
    (IsNoetherian.noetherian (Submodule.span S H))
  let E := (Fintype.equivFin t).symm
  let v := fun i => (E i).val
  choose e he using fun i => (show ∃ d, v i ∈ σ.ker.grade d from sub (E i).property)
  apply presentation_of_span σ v e he
  intro d x hx
  have ran : Set.range v = (t : Set (σ.J → S)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (E i).property
    · intro hy
      obtain ⟨i, hi⟩ := E.surjective ⟨y, hy⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  rw [ran, ← span]
  exact Submodule.subset_span (show x ∈ H from ⟨d, hx⟩)

end ProjSpaceCech.GradedModule.Presentation
