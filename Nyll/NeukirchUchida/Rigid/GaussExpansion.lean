/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Coordinates for a rational function of least degree

If `x = p(t)/q(t)` is nonconstant of degree at most `m`, every element
of `F(t)` is a quotient of polynomials evaluated at `x` whose coefficients
are polynomials in `t` of degree strictly less than `m`.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Polynomial IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {x t : E} {m : ℕ}

private theorem coeff_mul_map {S : Submodule F E} {p : E[X]} (hp : ∀ n, p.coeff n ∈ S)
    (q : F[X]) (n : ℕ) : (p * q.map (algebraMap F E)).coeff n ∈ S := by
  rw [coeff_mul]
  refine S.sum_mem fun i _ ↦ ?_
  rw [coeff_map, mul_comm, ← Algebra.smul_def]
  exact S.smul_mem _ (hp _)

private theorem span_expansion (S : Submodule F E) {y : E}
    (hy : y ∈ Submodule.span F⟮x⟯ (S : Set E)) :
    ∃ p : E[X], ∃ q : F[X], aeval x q ≠ 0 ∧ y * aeval x q = p.eval x ∧ ∀ n, p.coeff n ∈ S := by
  have hbase (z : E) (hz : z ∈ S) :
      ∃ p : E[X], ∃ q : F[X], aeval x q ≠ 0 ∧ z * aeval x q = p.eval x ∧
        ∀ n, p.coeff n ∈ S := by
    refine ⟨C z, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one, eval_C],
      fun n ↦ ?_⟩
    rw [coeff_C]
    split
    · exact hz
    · exact S.zero_mem
  induction hy using Submodule.span_induction with
  | mem y hy => exact hbase y hy
  | zero => exact hbase _ S.zero_mem
  | add y z _ _ hy hz =>
    obtain ⟨p, q, hq, he, hp⟩ := hy
    obtain ⟨r, s, hs, hf, hr⟩ := hz
    refine ⟨p * s.map (algebraMap F E) + r * q.map (algebraMap F E), q * s,
      by rw [map_mul]; exact mul_ne_zero hq hs, ?_, fun n ↦ ?_⟩
    · rw [eval_add, eval_mul, eval_mul, eval_map_algebraMap, eval_map_algebraMap, ← he, ← hf,
        map_mul, add_mul, ← mul_assoc, ← mul_assoc, mul_right_comm z]
    · rw [coeff_add]
      exact S.add_mem (coeff_mul_map hp _ _) (coeff_mul_map hr _ _)
  | smul c y _ hy =>
    obtain ⟨p, q, hq, he, hp⟩ := hy
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      exact hbase _ S.zero_mem
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff F (c : E)).mp c.property
    have hs : aeval x s ≠ 0 := fun h₀ ↦ hc (Subtype.ext (h.trans (by rw [h₀, div_zero]; rfl)))
    refine ⟨p * r.map (algebraMap F E), q * s, by rw [map_mul]; exact mul_ne_zero hq hs, ?_,
      coeff_mul_map hp _⟩
    rw [eval_mul, eval_map_algebraMap, ← he, map_mul, Algebra.smul_def]
    change (c : E) * y * _ = _
    rw [h, mul_assoc, ← mul_assoc y, mul_left_comm, div_mul_cancel₀ _ hs]

private theorem degree_bound (hx : x ∉ Set.range (algebraMap F E))
    {p q : F[X]} (hq : aeval t q ≠ 0) (he : aeval t p = x * aeval t q) :
    IsIntegral F⟮x⟯ t ∧ (minpoly F⟮x⟯ t).natDegree ≤ max p.natDegree q.natDegree := by
  let z : F⟮x⟯ := ⟨x, mem_adjoin_simple_self _ _⟩
  let P := p.map (algebraMap F F⟮x⟯) - C z * q.map (algebraMap F F⟮x⟯)
  have hP : P ≠ 0 := by
    intro hz
    let n := q.natDegree
    have hn : q.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr (fun h ↦ hq (by rw [h, map_zero]))
    have hh := congrArg (fun r : (F⟮x⟯)[X] ↦ r.coeff n) hz
    simp only [P, coeff_sub, coeff_map, coeff_C_mul, coeff_zero, sub_eq_zero] at hh
    have eq := congrArg (algebraMap F⟮x⟯ E) hh
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at eq
    exact hx ⟨p.coeff n / q.coeff n, by rw [map_div₀]; exact
      (div_eq_iff ((_root_.map_ne_zero _).mpr hn)).mpr eq⟩
  have h0 : aeval t P = 0 := by
    unfold P
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap,
      aeval_map_algebraMap, he, sub_eq_zero]
    rfl
  have hint := (show IsAlgebraic F⟮x⟯ t from ⟨P, hP, h0⟩).isIntegral
  exact ⟨hint, (natDegree_le_of_dvd (minpoly.dvd _ _ h0) hP).trans
    ((natDegree_sub_le _ _).trans (max_le_max natDegree_map_le
      ((natDegree_C_mul_le _ _).trans natDegree_map_le)))⟩

/-- A uniform bound on the degree in the original parameter for the
coefficients of all rational expansions in the new parameter. -/
theorem bounded_expansion (ht : F⟮t⟯ = ⊤) (hx : x ∉ Set.range (algebraMap F E))
    {p q : F[X]} (hq : aeval t q ≠ 0) (he : aeval t p = x * aeval t q)
    (hp : p.natDegree ≤ m) (hq' : q.natDegree ≤ m) (y : E) :
    ∃ P Q : E[X], Q.eval x ≠ 0 ∧ y * Q.eval x = P.eval x ∧
      ∀ n, (∃ a : F[X], a.natDegree < m ∧ P.coeff n = aeval t a) ∧
        ∃ b : F[X], b.natDegree < m ∧ Q.coeff n = aeval t b := by
  obtain ⟨hint, hdeg⟩ := degree_bound hx hq he
  have hd := hdeg.trans (max_le hp hq')
  have hm := ((minpoly.natDegree_pos hint).trans_le hd).ne'
  let S := Submodule.span F (Set.range fun i : Fin m ↦ t ^ (i : ℕ))
  have hy : y ∈ (F⟮x⟯⟮t⟯).toSubalgebra := by
    rw [adjoin_eq_top_of_adjoin_eq_top F ht]
    trivial
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨f, hf⟩ := hy
  have hspan : y ∈ Submodule.span F⟮x⟯ (S : Set E) := by
    refine Submodule.span_mono ?_ (hint.mem_span_pow ⟨f, hf.symm⟩)
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i, i.isLt.trans_le hd⟩, rfl⟩
  obtain ⟨P, b, hb, h, hP⟩ := span_expansion S hspan
  refine ⟨P, b.map (algebraMap F E), by rwa [eval_map_algebraMap], by rwa [eval_map_algebraMap],
    fun n ↦ ⟨(PowerBasis.mem_span_pow hm).mp (hP n), C (b.coeff n), ?_, ?_⟩⟩
  · rw [natDegree_C]
    exact Nat.pos_of_ne_zero hm
  · rw [coeff_map, aeval_C]

end Nyll.NeukirchUchida.Rigid
