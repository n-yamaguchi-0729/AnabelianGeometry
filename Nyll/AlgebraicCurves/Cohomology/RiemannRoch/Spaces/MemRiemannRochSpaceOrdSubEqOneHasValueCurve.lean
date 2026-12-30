/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceHasValueMul

/-! # Simultaneous prescribed values, simple vanishing and avoidance

Interpolate on the constrained set first. Its kernel still separates a
single point. Each remaining restriction excludes a finite set of values
of a nonzero linear form on this kernel. At the distinguished point use
the first coefficient after subtracting the prescribed constant.
-/

public section

namespace AlgebraicCurve

private theorem avoidValues {k V ι : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    (L : ι → V →ₗ[k] k) (bad : ι → Finset k) (s : Finset ι)
    (nz : ∀ i ∈ s, ∃ y, L i y ≠ 0) : ∃ x, ∀ i ∈ s, L i x ∉ bad i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | insert i s hi ih =>
    obtain ⟨x, old⟩ := ih fun j hj => nz j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy⟩ := nz i (Finset.mem_insert_self i s)
    let forbidden := (insert i s).biUnion fun j =>
      (bad j).image fun b => (b - L j x) / L j y
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset forbidden
    refine ⟨x + t • y, fun j hj h => ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at h
    by_cases z : L j y = 0
    · have ne : j ≠ i := fun e => hy (e ▸ z)
      rw [z, mul_zero, add_zero] at h
      exact old j ((Finset.mem_insert.mp hj).resolve_left ne) h
    apply ht
    refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨_, h, ?_⟩⟩
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ z]

section

variable {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  [IsCurveOver k F]

theorem section_from_dimension_formula {C : Divisor k F} {gen : ℕ}
    (formula : ∀ D : Divisor k F, (ell D : ℤ) - ell (C - D) = D.degree + 1 - gen)
    (D : Divisor k F)
    (large : 2 * (gen : ℤ) ≤ D.degree) (v : Place k F) :
    ∃ g ∈ LSpace D, g ∉ LSpace (D - Finsupp.single v 1) := by
  let B : Divisor k F := D - Finsupp.single v 1
  have degree : B.degree = D.degree - 1 := by
    unfold B
    rw [map_sub, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one]
  have d := ell_of_canonical_formula formula D (by omega)
  have b := ell_of_canonical_formula formula B (by omega)
  have small : LSpace B ≤ LSpace D :=
    lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
  by_contra! h
  have eq : LSpace B = LSpace D := le_antisymm small (fun x hx => h x hx)
  have equal : ell B = ell D := congrArg (fun S : Submodule k F => Module.finrank k ↥S) eq
  omega

private noncomputable def points (S : Finset (Place k F)) : Divisor k F :=
  ∑ z ∈ S, Finsupp.single z (1 : ℤ)

omit [IsAlgClosed k] [IsCurveOver k F] in
open scoped Classical in
private theorem points_apply (S : Finset (Place k F)) (v : Place k F) :
    points S v = if v ∈ S then 1 else 0 := by
  simp only [points, sum_apply, Finsupp.single_apply, Finset.sum_ite_eq]

private theorem points_degree (S : Finset (Place k F)) : Divisor.degree (points S) = S.card := by
  simp only [points, map_sum, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one, Finset.sum_const, nsmul_eq_mul]

/-- Interpolate the leading coefficients of sections using the given local weights. -/
theorem weighted_interpolation_of_dimension_formula {C : Divisor k F} {gen : ℕ}
    (formula : ∀ D : Divisor k F, (ell D : ℤ) - ell (C - D) = D.degree + 1 - gen)
    (E : Divisor k F) (P : Finset (Place k F)) (t : Place k F → F)
    (ht : ∀ z ∈ P, t z ≠ 0 ∧ z.ord (t z) = E z)
    (size : 2 * (gen : ℤ) + P.card ≤ E.degree + 1) (c : Place k F → k) :
    ∃ g ∈ LSpace E, ∀ z ∈ P, z.HasValue (t z * g) (c z) := by
  classical
  have large : 2 * (gen : ℤ) - 1 ≤ (E - points P).degree := by
    rw [map_sub, points_degree]
    omega
  let v : ↥P → Place k F := Subtype.val
  have step (i : ↥P) :
      ∃ g ∈ LSpace (E - ∑ j ∈ Finset.univ.erase i, Finsupp.single (v j) 1),
        g ∉ LSpace (E - ∑ j, Finsupp.single (v j) 1) := by
    let A : Divisor k F := E - ∑ j ∈ Finset.univ.erase i, Finsupp.single (v j) 1
    have eq : E - points P = A - Finsupp.single (v i) 1 := by
      unfold A
      rw [sub_sub, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      exact congrArg (E - ·) (Finset.sum_coe_sort P (fun z => Finsupp.single z (1 : ℤ))).symm
    rw [eq, map_sub, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one] at large
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← sub_sub]
    exact section_from_dimension_formula formula A (by omega) (v i)
  obtain ⟨g, hg, hv⟩ := exists_mem_riemannRochSpace_forall_hasValue_mul_of_exists_not_mem
    E v Subtype.val_injective (t ∘ v) (fun i => ht _ i.property) step (c ∘ v)
  exact ⟨g, hg, fun z hz => hv ⟨z, hz⟩⟩

variable [Algebra.EssFiniteType k F]

theorem exists_section_of_large_degree (D : Divisor k F)
    (large : 2 * (genusFF k F : ℤ) ≤ D.degree) (v : Place k F) :
    ∃ g ∈ LSpace D, g ∉ LSpace (D - Finsupp.single v 1) := by
  obtain ⟨_, formula⟩ := exists_canonicalDivisor_genusFF_riemannRoch k F
  exact section_from_dimension_formula formula D large v

private theorem prescribe (E : Divisor k F) (P : Finset (Place k F))
    (free : ∀ z ∈ P, E z = 0) (large : 2 * (genusFF k F : ℤ) ≤ (E - points P).degree)
    (c : Place k F → k) : ∃ g ∈ LSpace E, ∀ z ∈ P, z.HasValue g (c z) := by
  obtain ⟨_, formula⟩ := exists_canonicalDivisor_genusFF_riemannRoch k F
  rw [map_sub, points_degree] at large
  obtain ⟨g, hg, hv⟩ := weighted_interpolation_of_dimension_formula formula E P
    (fun _ => 1) (fun z hz => ⟨one_ne_zero, z.ord_one.trans (free _ hz).symm⟩) (by omega) c
  exact ⟨g, hg, fun z hz => by simpa only [one_mul] using hv z hz⟩

end

theorem exists_mem_riemannRochSpace_ord_sub_eq_one_hasValue_of_degree_bound
    (k F : Type*) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurveOver k F]
      [Algebra.EssFiniteType k F]
    (U Zv Za : Finset (Place k F)) (t₀ : Place k F) (β : k)
    (val : Place k F → k) (bad : Finset k)
    (hUZv : Disjoint U Zv) (hUZa : Disjoint U Za) (hZ : Disjoint Zv Za)
    (ht₀U : t₀ ∉ U) (ht₀v : t₀ ∉ Zv) (ht₀a : t₀ ∉ Za)
    (hcard : Zv.card + 2 * genusFF k F + 1 ≤ U.card) :
    ∃ g : F,
      g ∈ riemannRochSpace (∑ u ∈ U, Finsupp.single u (1 : ℤ)) ∧
      t₀.ord (g - algebraMap k F β) = 1 ∧
      (∀ z ∈ Zv, z.HasValue g (val z)) ∧
      (∀ z ∈ Za, ∃ γ : k, γ ∉ bad ∧ z.HasValue g γ) := by
  classical
  let P := insert t₀ Zv
  let E := points U
  let D : Divisor k F := E - points P
  have avoiding : Disjoint U P := Finset.disjoint_insert_right.mpr ⟨ht₀U, hUZv⟩
  have free (z) (hz : z ∈ P) : E z = 0 := by
    rw [show E = points U from rfl, points_apply,
      ite_eq_right (Finset.disjoint_right.mp avoiding hz)]
  have large : 2 * (genusFF k F : ℤ) ≤ Divisor.degree D := by
    unfold D E P
    rw [map_sub, points_degree, points_degree, Finset.card_insert_of_notMem ht₀v]
    omega
  let c (z : Place k F) := if z = t₀ then β else val z
  obtain ⟨g, hg, given⟩ := prescribe E P free large c
  have vanish (z) (hz : z ∈ P) : D z = -1 := by
    unfold D
    rw [sub_apply, free z hz, points_apply, ite_eq_left hz, zero_sub]
  have marked : t₀ ∈ P := Finset.mem_insert_self _ _
  have residual (z) (hz : z ∈ Za) : D z = 0 := by
    have out : z ∉ P := fun h => (Finset.mem_insert.mp h).elim
      (fun e => ht₀a (e ▸ hz)) (fun h' => Finset.disjoint_right.mp hZ hz h')
    unfold D E
    rw [sub_apply, points_apply, points_apply,
      ite_eq_right (Finset.disjoint_right.mp hUZa hz), ite_eq_right out, sub_zero]
  let u (z : Place k F) := z.uniformizer ^ (D z)
  have order (z) : u z ≠ 0 ∧ z.ord (u z) = D z :=
    ⟨zpow_ne_zero _ z.uniformizer_ne_zero, by unfold u; rw [Place.ord_zpow, Place.ord_uniformizer,
      mul_one]⟩
  let L (z) := LSpace.weightedEval (D := D) (v := z) (order z)
  let r := g - algebraMap k F β
  let s := insert t₀ Za
  have regular (z) (hz : z ∈ s) : u z * r ∈ z.toValuationSubring := by
    by_cases zero : r = 0
    · rw [zero, mul_zero]
      exact zero_mem _
    rw [Place.integral_iff_order, z.ord_mul (order z).1 zero, (order z).2]
    rcases Finset.mem_insert.mp hz with eq | other
    · subst z
      have h : t₀.HasValue g β := by simpa only [c, ite_true] using given t₀ marked
      rw [Place.hasValue_iff_vanishesAt_sub, Place.vanishesAt_iff] at h
      have pos : 0 < t₀.ord r := h.resolve_left zero
      rw [vanish _ marked]
      omega
    rw [residual _ other, zero_add, ← Place.integral_iff_order]
    apply z.toValuationSubring.sub_mem _ (z.hasValue_algebraMap β).mem
    change g ∈ z.toValuationSubring
    rw [Place.mem_iff_adicValuation_le_one]
    have h := (show ∀ w, w.adicValuation g ≤ WithZero.exp (points U w) from hg) z
    rwa [points_apply, ite_eq_right (Finset.disjoint_right.mp hUZa other), WithZero.exp_zero] at h
  let b (z : Place k F) := z.evalAt (u z * r)
  let forbidden (z) := insert (-b z) (bad.image fun a => a - β - b z)
  obtain ⟨y, ok⟩ := avoidValues L forbidden s (by
    intro z _
    obtain ⟨x, hx, out⟩ := exists_section_of_large_degree D large z
    exact ⟨⟨x, hx⟩, fun eq => out ((LSpace.eval_kernel (order z) ⟨x, hx⟩).mp eq)⟩)
  have adjusted (z) (hz : z ∈ s) : z.HasValue (u z * (r + y.val)) (b z + L z y) := by
    have mem := regular z hz
    have valR : z.HasValue (u z * r) (b z) :=
      ⟨mem, (z.algebraMap_evalAt (z.isRational_iff_deg_eq_one.mpr
        (IsCurveOver.deg_eq_one_of_isAlgClosed z)) mem).symm⟩
    rw [mul_add]
    exact valR.add (LSpace.weightedValue (order z) y)
  have nn : 0 ≤ points P := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
  have sum : r + y.val + algebraMap k F β = g + y.val := by unfold r; abel
  refine ⟨g + y.val, (LSpace E).add_mem hg (lSpace_mono (sub_le_self E nn) y.property), ?_, ?_, ?_⟩
  · have here : t₀ ∈ s := Finset.mem_insert_self _ _
    have nz : b t₀ + L t₀ y ≠ 0 := fun eq => ok _ here
      (Finset.mem_insert.mpr (.inl (eq_neg_of_add_eq_zero_right eq)))
    have hv := adjusted t₀ here
    have z := hv.ord_eq_zero nz
    rw [t₀.ord_mul (order t₀).1 (right_ne_zero_of_mul (hv.ne_zero nz)), (order t₀).2,
      vanish _ marked] at z
    rw [← sum, add_sub_cancel_right]
    omega
  · intro z hz
    have inside : z ∈ P := Finset.mem_insert_of_mem hz
    have hy : z.HasValue y.val 0 := by
      rw [Place.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, Place.vanishesAt_iff]
      exact (mem_riemannRochSpace_iff.mp y.property z).imp_right fun h => by
        rw [vanish _ inside] at h
        omega
    have ne : z ≠ t₀ := fun e => ht₀v (e ▸ hz)
    simpa only [c, ite_eq_right ne, add_zero] using (given _ inside).add hy
  · intro z hz
    have inside : z ∈ s := Finset.mem_insert_of_mem hz
    refine ⟨b z + L z y + β, fun badValue => ok z inside ?_, ?_⟩
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨_, badValue, by abel⟩))
    · have h := adjusted z inside
      rw [show u z = 1 by unfold u; rw [residual z hz, zpow_zero], one_mul] at h
      rw [← sum]
      exact h.add (z.hasValue_algebraMap β)

theorem exists_mem_riemannRochSpace_ord_sub_eq_one_hasValue_of_isCurveOver_of_essFiniteType
    (k F : Type*) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurveOver k F]
      [Algebra.EssFiniteType k F]
    (U Zv Za : Finset (Place k F)) (t₀ : Place k F) (β : k)
    (val : Place k F → k) (bad : Finset k)
    (hUZv : Disjoint U Zv) (hUZa : Disjoint U Za) (hZ : Disjoint Zv Za)
    (ht₀U : t₀ ∉ U) (ht₀v : t₀ ∉ Zv) (ht₀a : t₀ ∉ Za)
    (hcard : Zv.card + 2 * genusFF k F + 2 ≤ U.card) :
    ∃ g : F,
      g ∈ riemannRochSpace (∑ u ∈ U, Finsupp.single u (1 : ℤ)) ∧
      t₀.ord (g - algebraMap k F β) = 1 ∧
      (∀ z ∈ Zv, z.HasValue g (val z)) ∧
      (∀ z ∈ Za, ∃ γ : k, γ ∉ bad ∧ z.HasValue g γ) := by
  exact exists_mem_riemannRochSpace_ord_sub_eq_one_hasValue_of_degree_bound
    k F U Zv Za t₀ β val bad hUZv hUZa hZ ht₀U ht₀v ht₀a (by omega)

end AlgebraicCurve
