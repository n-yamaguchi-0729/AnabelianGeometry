/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Detection
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.SmallVectors

/-!
# From approximate to exact interpolation

On a fixed finite array of integral points we may choose one threshold
before taking a subset of the array. This allows the partition into
residues to depend on the spacing.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

variable {ι : Type} {α R : Type*} [CommRing R]
  (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]

private theorem integral_grid_mem_range {E : ℕ} (v : α → ι → R)
    {f : MvPolynomial ι R} (hf : f.totalDegree ≤ E) :
    (algebraMap R L ∘ fun i ↦ MvPolynomial.eval (v i) f) ∈
      (gridRestrictions (algebraMap R L) E v).range := by
  have hdeg : (MvPolynomial.map (algebraMap R L) f).totalDegree ≤ E := by
    rw [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective f
      (IsFractionRing.injective R L)]
    exact hf
  let g : MvPolynomial.restrictTotalDegree ι L E :=
    ⟨MvPolynomial.map (algebraMap R L) f, (MvPolynomial.mem_restrictTotalDegree ι E _).mpr hdeg⟩
  refine LinearMap.mem_range.mpr ⟨g, funext fun i ↦ ?_⟩
  rw [gridRestrictions_apply]
  exact (MvPolynomial.map_eval (algebraMap R L) (v i) f).symm

/-- Simultaneous interpolation on all subsets of a fixed finite grid.
Any array growing at most like `w t ^ D` and agreeing modulo `t ^ (D + 1)`
with the values of an integral polynomial of total degree at most `E`
is interpolated exactly by a polynomial over the fraction field of total
degree at most `E`, as soon as `w t` is sufficiently large. -/
theorem exists_interpolation_threshold [IsDomain R] [Finite α] (w : AbsoluteValue R ℕ)
    (v : α → ι → R) (C : α → ℕ) (D E : ℕ) :
    ∃ T : ℕ, ∀ t : R, t ≠ 0 → T < w t → ∀ y : α → R, (∀ i, w (y i) ≤ C i * w t ^ D) →
      ∀ (s : Set α) (f : MvPolynomial ι R), f.totalDegree ≤ E →
        (∀ i ∈ s, t ^ (D + 1) ∣ MvPolynomial.eval (v i) f - y i) →
        ∃ g : MvPolynomial ι L, g.totalDegree ≤ E ∧
          ∀ i ∈ s, MvPolynomial.eval (algebraMap R L ∘ v i) g = algebraMap R L (y i) := by
  choose T hT using fun s : Set α ↦ exists_subspace_threshold w
    (gridRestrictions (algebraMap R L) E (fun i : s ↦ v i.val)).range (fun i : s ↦ C i.val) D
  obtain ⟨M, hM⟩ := (Set.finite_range T).bddAbove
  refine ⟨M, fun t ht ht' y hy s f hf h ↦ ?_⟩
  have h₁ := hT s t ht (lt_of_le_of_lt (hM ⟨s, rfl⟩) ht')
    (fun i ↦ MvPolynomial.eval (v i.val) f) (fun i ↦ y i.val)
    (integral_grid_mem_range L _ hf) (fun i ↦ hy i.val) (fun i ↦ h i.val i.prop)
  obtain ⟨g, hg⟩ := LinearMap.mem_range.mp h₁
  refine ⟨g.val, (MvPolynomial.mem_restrictTotalDegree ι E _).mp g.prop, fun i hi ↦ ?_⟩
  exact (gridRestrictions_apply (algebraMap R L) E (fun j : s ↦ v j.val) g ⟨i, hi⟩).symm.trans
    (congrFun hg ⟨i, hi⟩)

end HilbertianFields.IntegralSpecialization
