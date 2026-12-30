/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Congruences
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Finitely many residue classes of roots

The residue domain itself can be infinite. A monic polynomial still has
at most its degree many distinct residual roots.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]

/-- Representatives for the roots of a monic polynomial modulo a prime,
with a bound independent of the residue domain. -/
theorem exists_root_representatives {f : R[X]} (hf : f.Monic) {p : R} (hp : Prime p) :
    ∃ s : Finset R, s.card ≤ f.natDegree ∧
      ∀ y : R, p ∣ f.eval y → ∃ a ∈ s, p ∣ y - a := by
  classical
  let I := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let π := Ideal.Quotient.mk I
  let g := f.map π
  have hg : g ≠ 0 := (hf.map π).ne_zero
  choose a ha using (Ideal.Quotient.mk_surjective (I := I))
  refine ⟨g.roots.toFinset.image a, Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans (hf.natDegree_map π).le)),
    fun y hy ↦ ?_⟩
  have hy' : π y ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    exact (eval_map_apply π y).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hy))
  refine ⟨a (π y), Finset.mem_image_of_mem _ hy', ?_⟩
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (ha (π y)).symm)

/-- One finite set of representatives works on every grid with spacing
divisible by the prime. -/
theorem exists_grid_representatives {F : Polynomial (MvPolynomial ι R)}
    (hF : F.Monic) (c : ι → R) {p : R} (hp : Prime p) :
    ∃ s : Finset R, ∀ (t : R), p ∣ t → ∀ (n : ι → R) (y : R),
      (fibre F (latticePoint c t n)).eval y = 0 → ∃ a ∈ s, p ∣ y - a := by
  obtain ⟨s, _, hs⟩ := exists_root_representatives (hF.map (MvPolynomial.eval c)) hp
  exact ⟨s, fun _ h _ y hy ↦ hs y (h.trans (dvd_origin_of_root hy))⟩

end HilbertianFields.IntegralSpecialization
