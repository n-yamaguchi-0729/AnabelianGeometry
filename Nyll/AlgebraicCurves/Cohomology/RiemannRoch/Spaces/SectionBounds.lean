/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Mathlib.Tactic.Linarith
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring

/-! # Successive residue coefficients

A residue map on bounded families detects the next allowed order at one place.
Restricting it to diagonal families gives the corresponding estimate on sections.
-/

public section

namespace AlgebraicCurve

open Module

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Induction on a divisor interval by adding one place at a time. -/
theorem Divisor.interval_induction [IsCurveOver K F] {D E : Divisor K F} (h : D ≤ E)
    (motive : Divisor K F → Prop) (start : motive D)
    (step : ∀ A : Divisor K F, ∀ v : Place K F, D ≤ A - Finsupp.single v 1 →
      motive (A - Finsupp.single v 1) → motive A) : motive E := by
  classical
  revert h
  apply (measure fun A : Divisor K F => (Divisor.degree (A - D)).toNat).wf.induction E
  intro A ih h
  by_cases eq : A = D
  · exact eq.symm ▸ start
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr eq)
  have strict := Finsupp.mem_support_iff.mp hv
  rw [sub_apply] at strict
  have lower : D ≤ A - Finsupp.single v 1 := by
    intro p
    rw [sub_apply]
    by_cases e : p = v
    · subst p
      rw [Finsupp.single_eq_same]
      have := h v
      omega
    rw [Finsupp.single_eq_of_ne e, sub_zero]
    exact h p
  apply step A v lower
  refine ih _ ?_ lower
  change (Divisor.degree (A - Finsupp.single v 1 - D)).toNat < (Divisor.degree (A - D)).toNat
  have : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
  have positive : 0 < v.deg := Module.finrank_pos
  have nn := Divisor.degree_nonneg_of_nonneg (D := A - Finsupp.single v 1 - D)
    (show 0 ≤ A - Finsupp.single v 1 - D from sub_nonneg.mpr lower)
  rw [map_sub, map_sub, Divisor.degree_single, one_mul] at nn
  rw [map_sub, map_sub, Divisor.degree_single, one_mul, map_sub]
  omega

theorem lSpace_eq_bot_of_degree_neg {D : Divisor K F} [IsCurveOver K F]
    (hD : Divisor.degree D < 0) : LSpace D = ⊥ := by
  by_contra nontrivial
  obtain ⟨f, sectionD, nz⟩ := (Submodule.ne_bot_iff _).mp nontrivial
  obtain ⟨A, val, degree⟩ := HasPrincipalDivisors.exists_divisor (K := K) f nz
  have dominates : -D ≤ A := by
    intro v
    rw [neg_apply, val]
    exact (mem_lSpace_iff_ord.mp sectionD).resolve_left nz v
  have nn := Divisor.degree_nonneg_of_nonneg (D := A - -D) (show 0 ≤
    A - -D from sub_nonneg.mpr dominates)
  rw [map_sub, map_neg, degree] at nn
  omega

theorem ell_eq_zero_of_degree_neg {D : Divisor K F} [IsCurveOver K F]
    (hD : Divisor.degree D < 0) : ell D = 0 :=
  show finrank K (LSpace D) = 0 by rw [lSpace_eq_bot_of_degree_neg hD, finrank_bot]

theorem adele_residue_exact (D : Divisor K F) (v : Place K F) :
    ∃ r : adeleBdd D →ₗ[K] v.ResidueField, Function.Surjective r ∧
      LinearMap.ker r = (adeleBdd (D - Finsupp.single v 1)).comap (adeleBdd D).subtype := by
  classical
  obtain ⟨x, hx⟩ := v.exists_ord_eq_one
  have nx : x ≠ 0 := by
    intro eq
    rw [eq, Place.ord_zero] at hx
    omega
  let t := x ^ D v
  have nt : t ≠ 0 := zpow_ne_zero _ nx
  have order : v.ord t = D v := by unfold t; rw [Place.ord_zpow, hx, mul_one]
  have normalize (y : F) :
      v.adicValuation y ≤ WithZero.exp (D v) ↔ t * y ∈ v.toValuationSubring := by
    by_cases zero : y = 0
    · rw [zero, mul_zero, map_zero]
      exact iff_of_true zero_le (zero_mem _)
    rw [v.adicValuation_eq_exp_neg_ord zero, WithZero.exp_le_exp, v.integral_iff_order,
      v.ord_mul nt zero, order]
    omega
  let scaled : adeleBdd D →ₗ[K] v.toValuationSubring :=
    { toFun := fun a => ⟨t * a.val v, (normalize _).mp (a.property v)⟩
      map_add' := fun a b => Subtype.ext (mul_add t (a.val v) (b.val v))
      map_smul' := fun c a => by
        apply Subtype.ext
        rw [RingHom.id_apply, Algebra.smul_def]
        change t * (c • a.val v) = (algebraMap K v.toValuationSubring c : F) * (t * a.val v)
        rw [Algebra.mul_smul_comm, Algebra.smul_def]
        congr 1 }
  have onto : Function.Surjective scaled := by
    intro y
    let a : Place K F → F := Pi.single v (t⁻¹ * y.val)
    have evaluation : t * a v = y.val := by
      unfold a
      rw [Pi.single_eq_same, mul_inv_cancel_left₀ nt]
    have bounded : a ∈ adeleBdd D := by
      intro w
      by_cases e : w = v
      · subst w
        rw [normalize, evaluation]
        exact y.property
      unfold a
      rw [Pi.single_eq_of_ne e, map_zero]
      exact zero_le
    exact ⟨⟨a, bounded⟩, Subtype.ext evaluation⟩
  let res := (Algebra.linearMap v.toValuationSubring v.ResidueField).restrictScalars K
  have res_apply (y : v.toValuationSubring) : res y = IsLocalRing.residue _ y := by
    rw [show res y = algebraMap v.toValuationSubring v.ResidueField y from rfl,
      IsLocalRing.ResidueField.algebraMap_eq]
  have surj : Function.Surjective res := fun z => by
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (R := v.toValuationSubring) z
    exact ⟨y, (res_apply y).trans hy⟩
  refine ⟨res.comp scaled, surj.comp onto, ?_⟩
  ext a
  rw [LinearMap.mem_ker, LinearMap.comp_apply, res_apply, IsLocalRing.residue_eq_zero_iff]
  have localTest : scaled a ∈ IsLocalRing.maximalIdeal v.toValuationSubring ↔
      v.adicValuation (a.val v) ≤ WithZero.exp (D v - 1) := by
    change (⟨t * a.val v, (normalize _).mp (a.property v)⟩ : v.toValuationSubring) ∈ _ ↔ _
    rw [v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos]
    by_cases z : a.val v = 0
    · rw [z, mul_zero, map_zero]
      exact iff_of_true (.inl rfl) zero_le
    rw [or_iff_right (mul_ne_zero nt z), v.ord_mul nt z, order, v.adicValuation_eq_exp_neg_ord z,
      WithZero.exp_le_exp]
    omega
  rw [localTest]
  constructor
  · intro test w
    rw [sub_apply]
    by_cases e : w = v
    · subst w
      rw [Finsupp.single_eq_same]
      exact test
    rw [Finsupp.single_eq_of_ne e, sub_zero]
    exact a.property w
  · intro h
    have atV := (show a.val ∈ adeleBdd (D - Finsupp.single v 1) from h) v
    rw [sub_apply, Finsupp.single_eq_same] at atV
    exact atV

/-- A single coefficient tests whether a section obeys the tighter bound. -/
theorem section_residue_kernel (D : Divisor K F) (v : Place K F) :
    ∃ r : LSpace D →ₗ[K] v.ResidueField,
      LinearMap.ker r = (LSpace (D - Finsupp.single v 1)).comap (LSpace D).subtype := by
  obtain ⟨r, _, ker⟩ := adele_residue_exact D v
  let diag := ((diagonalHom K F).comp (LSpace D).subtype).codRestrict
    (adeleBdd D) (fun f => diagonal_mem_adeleBdd_iff.mpr f.property)
  refine ⟨r.comp diag, ?_⟩
  rw [LinearMap.ker_comp, ker]
  rfl

theorem ell_le_ell_sub_single_add_deg [IsCurveOver K F] (D : Divisor K F) (P : Place K F) :
    ell D ≤ ell (D - Finsupp.single P 1) + P.deg := by
  by_cases positive : 0 < ell D
  · have : Module.Finite K (LSpace D) := Module.finite_of_finrank_pos positive
    have : Module.Finite K P.ResidueField := IsCurveOver.finiteResidue P
    obtain ⟨r, ker⟩ := section_residue_kernel D P
    have sub : LSpace (D - Finsupp.single P 1) ≤ LSpace D :=
      lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
    have eq : finrank K (LinearMap.ker r) = ell (D - Finsupp.single P 1) := by
      rw [ker, (Submodule.comapSubtypeEquivOfLe sub).finrank_eq]
    have dim : finrank K (LinearMap.range r) + finrank K (LinearMap.ker r) = ell D :=
      r.finrank_range_add_finrank_ker
    have le : finrank K (LinearMap.range r) ≤ P.deg := Submodule.finrank_le _
    omega
  omega

theorem ell_le_degree_add_ellZero [IsCurveOver K F] {D : Divisor K F}
    (hD : 0 ≤ D) [FiniteDimensional K ↥(LSpace (0 : Divisor K F))] :
    (ell D : ℤ) ≤ Divisor.degree D + ell (0 : Divisor K F) := by
  refine Divisor.interval_induction hD
    (fun A => (ell A : ℤ) ≤ Divisor.degree A + ell (0 : Divisor K F)) ?_ ?_
  · rw [map_zero, zero_add]
  · intro A v _ ih
    rw [map_sub, Divisor.degree_single, one_mul] at ih
    have := ell_le_ell_sub_single_add_deg A v
    omega

end AlgebraicCurve
