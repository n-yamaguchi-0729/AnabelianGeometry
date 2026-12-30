/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SeparableClosure

/-!
# Descent of separable factors

The coefficients of any monic factor of a separable polynomial are separable.
Consequently, if a field is relatively separably closed in an extension,
every separable irreducible polynomial remains irreducible over the extension.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Monic divisors of a separable polynomial descend to the relative separable closure. -/
theorem isSeparable_coeff_of_dvd {p : F[X]} {q : E[X]} (hp : p.Separable)
    (hq : q.Monic) (hd : q ∣ p.map (algebraMap F E)) (n : ℕ) : IsSeparable F (q.coeff n) := by
  let A := AlgebraicClosure E
  let i := algebraMap E A
  have hd' : q.map i ∣ p.map (algebraMap F A) := by
    rw [IsScalarTower.algebraMap_eq F E A, ← Polynomial.map_map]
    exact Polynomial.map_dvd i hd
  have hL : q.map i ∈ lifts (algebraMap (separableClosure F A) A) := by
    apply (IsAlgClosed.splits _).mem_lift_of_roots_mem_range (hq.map i)
    intro x hx
    have hroot : p.aeval x = 0 := by
      rw [← eval_map_algebraMap, ← IsRoot.def, ← dvd_iff_isRoot]
      exact (dvd_iff_isRoot.mpr (mem_roots'.mp hx).2).trans hd'
    exact ⟨⟨x, mem_separableClosure_iff.mpr (hp.of_dvd (minpoly.dvd F x hroot))⟩, rfl⟩
  have hc := (lifts_iff_coeff_lifts _).mp hL n
  rw [coeff_map] at hc
  obtain ⟨a, ha⟩ := hc
  apply IsSeparable.tower_bot (E := A)
  rw [show algebraMap E A (q.coeff n) = a from ha.symm]
  exact mem_separableClosure_iff.mp a.property

/-- Relative separable closedness suffices to preserve separable irreducibility. -/
theorem irreducible_map_of_separableClosure
    (h : ∀ x : E, IsSeparable F x → x ∈ Set.range (algebraMap F E))
    {p : F[X]} (hi : Irreducible p) (hs : p.Separable) :
    Irreducible (p.map (algebraMap F E)) := by
  have hu : ¬ IsUnit (p.map (algebraMap F E)) := by
    rw [isUnit_iff_degree_eq_zero, degree_map]
    exact (degree_pos_of_irreducible hi).ne'
  rw [irreducible_iff_lt_natDegree_lt (Polynomial.map_ne_zero hi.ne_zero) hu, natDegree_map]
  intro q hq hdeg hd
  have hl : q ∈ lifts (algebraMap F E) :=
    (lifts_iff_coeff_lifts _).mpr fun n => h _ (isSeparable_coeff_of_dvd hs hq hd n)
  obtain ⟨r, hr, hrd, hrm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  rw [← hr, map_dvd_map'] at hd
  exact (irreducible_iff_lt_natDegree_lt hi.ne_zero hi.not_isUnit).mp hi r hrm
    (hrd.symm ▸ hdeg) hd

end HilbertianFields
