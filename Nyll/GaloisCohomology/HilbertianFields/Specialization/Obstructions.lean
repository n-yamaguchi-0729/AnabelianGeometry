/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Point
public import Mathlib.RingTheory.Localization.Integral

/-!
# Root obstructions to a Hilbert point

Clear denominators of monic separable irreducibles of degree greater than
one. Their finite products are still separable and have no generic root.
This gives a reduction to the simultaneous avoidance of linear factors.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField

variable {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Field F]

/-- A separable irreducible polynomial of degree other than one has no root. -/
theorem eval_ne_zero_of_irreducible {p : F[X]} (hi : Irreducible p)
    (hd : p.natDegree ≠ 1) (x : F) : p.eval x ≠ 0 := by
  intro he
  have h := (irreducible_X_sub_C x).associated_of_dvd hi (dvd_iff_isRoot.mpr he)
  have hle := natDegree_le_of_dvd h.dvd hi.ne_zero
  have hge := natDegree_le_of_dvd h.symm.dvd (irreducible_X_sub_C x).ne_zero
  exact hd ((le_antisymm hge hle).trans (natDegree_X_sub_C _))

/-- Normalized irreducible polynomials whose roots obstruct relative
separable closedness. -/
def IsRootObstruction (p : F[X]) : Prop :=
  p.Monic ∧ Irreducible p ∧ p.Separable ∧ p.natDegree ≠ 1

/-- Clearing denominators changes the generic polynomial by a nonzero constant. -/
theorem map_integerNormalization (p : (FractionRing R)[X]) :
    ∃ c : FractionRing R, c ≠ 0 ∧
      (IsLocalization.integerNormalization (nonZeroDivisors R) p).map
        (algebraMap R (FractionRing R)) = C c * p := by
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
  exact ⟨_, (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hb), he⟩

/-- Each obstruction gives a polynomial over the domain with the same
generic degree, separability and irreducibility. -/
theorem IsRootObstruction.clear {p : (FractionRing R)[X]} (hp : IsRootObstruction p) :
    let f := IsLocalization.integerNormalization (nonZeroDivisors R) p
    Irreducible (f.map (algebraMap R (FractionRing R))) ∧
      (f.map (algebraMap R (FractionRing R))).Separable ∧ f.natDegree ≠ 1 := by
  dsimp only
  obtain ⟨c, hc, he⟩ := map_integerNormalization p
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R))
    (IsLocalization.integerNormalization _ p), he, natDegree_C_mul hc]
  refine ⟨irreducible_mul_iff.mpr (.inr ⟨hp.2.1, hu⟩),
    ((separable_C c).mpr (isUnit_iff_ne_zero.mpr hc)).mul hp.2.2.1 ?_, hp.2.2.2⟩
  exact (isCoprime_zero_right.mpr hu).of_isCoprime_of_dvd_right (dvd_zero _)

/-- It is enough to avoid roots of one separable polynomial to avoid the
roots of a finite set of distinct normalized obstructions. -/
theorem obstruction_prod (s : Finset (FractionRing R)[X])
    (hs : ∀ p ∈ s, IsRootObstruction p) :
    let f := ∏ p ∈ s, IsLocalization.integerNormalization (nonZeroDivisors R) p
    (f.map (algebraMap R (FractionRing R))).Separable ∧
      ∀ b : FractionRing R, aeval b f ≠ 0 := by
  dsimp only
  constructor
  · rw [Polynomial.map_prod]
    refine Polynomial.separable_prod' ?_ fun p hp => (hs p hp).clear.2.1
    intro p hp q hq hne
    obtain ⟨c, hc, hcp⟩ := map_integerNormalization p
    obtain ⟨d, hd, hdq⟩ := map_integerNormalization q
    rw [hcp, hdq, isCoprime_mul_units_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd))]
    exact (hs p hp).2.1.coprime_iff_not_dvd.mpr fun h =>
      hne (eq_of_monic_of_associated (hs p hp).1 (hs q hq).1
        ((hs p hp).2.1.associated_of_dvd (hs q hq).2.1 h))
  · intro b
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    obtain ⟨c, hc, he⟩ := map_integerNormalization p
    rw [← eval_map_algebraMap, he, eval_mul, eval_C]
    exact mul_ne_zero hc (eval_ne_zero_of_irreducible (hs p hp).2.1 (hs p hp).2.2.2 b)

end HilbertianFields
