/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Newton
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Interpolation
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.RootBound
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.ResidualRoots

/-!
# Interpolating roots in residue classes

For every finite grid there is a spacing and a finite collection of
polynomials over the fraction field whose values supply all required
roots. Both the number of polynomials and their degree bound are
independent of the grid.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

private theorem eval_substitute_of_root {L : Type*} [Field L] [Algebra R L]
    {F : Polynomial (MvPolynomial ι R)} {c n : ι → R} {t y : R} {g : MvPolynomial ι L}
    (hy : (fibre F (latticePoint c t n)).eval y = 0)
    (hg : MvPolynomial.eval (algebraMap R L ∘ n) g = algebraMap R L y) :
    MvPolynomial.eval (algebraMap R L ∘ n) (substitute c t (algebraMap R L) g F) = 0 := by
  rw [eval_substitute, hg, eval₂_at_apply, hy, map_zero]

/-- A uniform bound on the total degrees needed to interpolate roots by
one polynomial over the fraction field per residual root, on any finite
set of grid indices. -/
theorem exists_residue_interpolation [IsDomain R] (L : Type*) [Field L] [Algebra R L]
    [IsFractionRing R L] (v : AbsoluteValue R ℕ) {F : Polynomial (MvPolynomial ι R)}
    (hF : F.Monic) (hroot : ∀ x : ι → R, ∃ y : R, (fibre F x).eval y = 0)
    {c : ι → R} {p : R} (hp : Prime p) (hp' : 1 < v p) (hs : SimpleResidues F c p) :
    ∃ (s : Finset R) (E : ℕ), ∀ (α : Type*) [Finite α] (w : α → ι → R),
      ∃ (t : R) (g : R → MvPolynomial ι L), t ≠ 0 ∧ (∀ r, (g r).totalDegree ≤ E) ∧
        ∀ i : α, ∃ r ∈ s, MvPolynomial.eval (algebraMap R L ∘ w i)
          (substitute c t (algebraMap R L) (g r) F) = 0 := by
  obtain ⟨s, hr⟩ := exists_grid_representatives hF c hp
  obtain ⟨D, hD⟩ := exists_grid_root_bound v hF c
  choose A hA using hD
  obtain ⟨E, hE⟩ := exists_residue_approximation F D
  refine ⟨s, E, fun α _ w ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_interpolation_threshold L v w (fun i ↦ A (w i)) D E
  obtain ⟨m, t, ht, ht'⟩ := exists_large_spacing v hp' T
  have ht₀ := v.pos_iff.mp ((Nat.zero_le T).trans_lt ht')
  have hpt : p ∣ t := ht ▸ dvd_pow_self p (Nat.succ_ne_zero m)
  choose y hy using fun i ↦ hroot (latticePoint c t (w i))
  have hb := hT t ht₀ ht' y fun i ↦ hA (w i) t ht₀ (y i) (hy i)
  have hex : ∀ r : R, ∃ g : MvPolynomial ι L, g.totalDegree ≤ E ∧
      ∀ i : α, p ∣ y i - r →
        MvPolynomial.eval (algebraMap R L ∘ w i) g = algebraMap R L (y i) := by
    intro r
    obtain ⟨f, hf, h⟩ := hE c p hs m t r ht
    exact hb {i | p ∣ y i - r} f hf fun i hi ↦ h (w i) (y i) (hy i) hi
  choose g hg h using hex
  refine ⟨t, g, ht₀, hg, fun i ↦ ?_⟩
  obtain ⟨r, hrs, hri⟩ := hr t hpt (w i) (y i) (hy i)
  exact ⟨r, hrs, eval_substitute_of_root (hy i) (h r i hri)⟩

end HilbertianFields.IntegralSpecialization
