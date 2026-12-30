/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Places.Orders.AdicValuationSubLe
public import Nyll.SchemeTheory.FunctionFields.IntermediateFieldFiniteDimensionalAdjoin
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Detecting field independence by principal parts -/

@[expose] public section

open IntermediateField
open AlgebraicCurves.Cohomology.RiemannRoch.Proofs
open IndexOfSpecialty_eq_of_genusReached.AlgebraicCurve
  (finrank_adeleBdd_quotient)

namespace AlgebraicCurve.Divisor

/-- A projection detecting the constant terms lets us divide a relation by t repeatedly. -/
private theorem independentByProjection
    {K F Q ι : Type*} [Field K] [Field F] [Algebra K F] [AddCommGroup Q] [Module K Q]
    [Finite ι] (t : F) (ht : t ≠ 0) (u : ι → F) (π : F →ₗ[K] Q)
    (free : LinearIndependent K (fun i => π (u i)))
    (kill : ∀ n : ℕ, ∀ i, π (t ^ (n + 1) * u i) = 0) :
    LinearIndependent K⟮t⟯ u := by
  classical
  let := Fintype.ofFinite ι
  have initialBlock (m : ℕ) :
      LinearIndependent K (fun q : Fin m × ι => t ^ q.1.val * u q.2) := by
    induction m with
    | zero =>
      apply Fintype.linearIndependent_iff.mpr
      exact fun _ _ q => Fin.elim0 q.1
    | succ m ih =>
      apply Fintype.linearIndependent_iff.mpr
      intro c rel
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at rel
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul] at rel
      have first : ∀ i, c (0, i) = 0 := by
        apply Fintype.linearIndependent_iff.mp free (fun i => c (0, i))
        simpa only [map_add, map_sum, map_smul, kill, smul_zero, Finset.sum_const_zero,
          add_zero, map_zero] using congrArg π rel
      have rest : ∀ q : Fin m × ι, c (q.1.succ, q.2) = 0 := by
        apply Fintype.linearIndependent_iff.mp ih (fun q => c (q.1.succ, q.2))
        rw [Fintype.sum_prod_type]
        apply mul_left_cancel₀ ht
        rw [mul_zero]
        simpa only [first, zero_smul, Finset.sum_const_zero, zero_add, pow_succ',
          mul_assoc, Finset.mul_sum, mul_smul_comm] using rel
      rintro ⟨j, i⟩
      exact Fin.cases (motive := fun k => c (k, i) = 0) (first i) (fun k => rest (k, i)) j
  apply IntermediateField.independentOverGeneratedField
  apply linearIndependent_iff_linearIndepOn_finset.mpr
  intro s
  let e : s → Fin (s.sup Prod.fst + 1) × ι :=
    fun q => (⟨q.val.1, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) q.property)⟩, q.val.2)
  exact (initialBlock _).comp e fun a b h => Subtype.ext (Prod.ext
    (congrArg (fun z => z.1.val) h) (congrArg (fun z : Fin (s.sup Prod.fst + 1) × ι => z.2) h))

/-- Each principal part supported by D supplies one independent vector over K(x). -/
theorem degree_le_finrank_adjoin_of_eq_max_neg_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    Divisor.degree D ≤ (Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F : ℤ) := by
  classical
  have effective : 0 ≤ D := fun v => by
    change 0 ≤ D v
    rw [hD]
    exact le_max_left _ _
  let U := adeleBdd D
  let Z := adeleBdd (0 : Divisor K F)
  let W := Z.comap U.subtype
  let Q := ↥U ⧸ W
  have inc : Z ≤ U := adeleBdd_mono effective
  obtain ⟨finite, rank⟩ := finrank_adeleBdd_quotient effective
  rw [map_zero, sub_zero] at rank
  obtain ⟨π, extπ⟩ := LinearMap.exists_extend W.mkQ
  have onU (a : U) : π a.val = W.mkQ a := LinearMap.congr_fun extπ a
  have vanish (a : Place K F → F) (ha : a ∈ Z) : π a = 0 := by
    exact (onU ⟨a, inc ha⟩).trans ((Submodule.Quotient.mk_eq_zero W).mpr ha)
  let clip : F →ₗ[K] (Place K F → F) :=
    { toFun := fun y v => if v ∈ D.support then y else 0
      map_add' := by
        intro a b
        funext v
        rw [Pi.add_apply]
        split <;> first | rfl | exact (add_zero _).symm
      map_smul' := by
        intro k a
        funext v
        rw [Pi.smul_apply, RingHom.id_apply]
        split <;> first | rfl | exact (smul_zero _).symm }
  have cut (a : F) (v : Place K F) : clip a v = if v ∈ D.support then a else 0 := rfl
  have lift (q : Q) : ∃ a : F, clip a ∈ U ∧ π (clip a) = q := by
    obtain ⟨y, rfl⟩ := W.mkQ_surjective q
    obtain ⟨a, bound⟩ := Place.exists_forall_adicValuation_sub_le D.support y.val (fun _ => 0)
    have err : clip a - y.val ∈ Z := by
      intro v
      rw [Pi.sub_apply, cut, zero_apply]
      by_cases h : v ∈ D.support
      · rw [ite_eq_left h]
        exact bound v h
      · have h0 : D v = 0 := Finsupp.notMem_support_iff.mp h
        rw [ite_eq_right h, zero_sub, Valuation.map_neg, ← h0]
        exact y.property v
    refine ⟨a, ?_, ?_⟩
    · simpa only [sub_add_cancel] using U.add_mem (inc err) y.property
    · have e := vanish _ err
      rw [map_sub, onU] at e
      exact sub_eq_zero.mp e
  let b := Module.finBasis K Q
  choose u bound values using fun i => lift (b i)
  have hx0 : x ≠ 0 := fun e => hx (e.symm ▸ isAlgebraic_zero)
  have independent : LinearIndependent K⟮x⁻¹⟯ u := by
    apply independentByProjection x⁻¹ (inv_ne_zero hx0) u (π.comp clip)
    · simpa only [LinearMap.comp_apply, values] using
        (show LinearIndependent K (fun i => b i) from b.linearIndependent)
    intro n i
    apply vanish
    intro v
    rw [cut, zero_apply, WithZero.exp_zero]
    by_cases h : v ∈ D.support
    · have pos : 0 < D v := lt_of_le_of_ne (effective v) (Finsupp.mem_support_iff.mp h).symm
      have value : WithZero.exp (D v) = v.adicValuation x := by
        have ord : D v = -v.ord x := by
          have := hD v
          omega
        rw [ord, Place.ord, neg_neg, WithZero.exp_log (v.adicValuation_ne_zero hx0)]
      have control := bound i v
      rw [cut, ite_eq_left h, value] at control
      have large : 1 ≤ v.adicValuation x := by
        simpa only [WithZero.exp_zero, value] using WithZero.exp_le_exp.mpr pos.le
      rw [ite_eq_left h, Valuation.map_mul, map_pow, map_inv₀, pow_succ, mul_assoc]
      calc
        _ ≤ 1 * ((v.adicValuation x)⁻¹ * v.adicValuation x) := by
          gcongr
          exact pow_le_one₀ zero_le (inv_le_one_of_one_le₀ large)
        _ = 1 := by rw [inv_mul_cancel₀ (v.adicValuation_ne_zero hx0), one_mul]
    · rw [ite_eq_right h, Valuation.map_zero]
      exact zero_le
  have fields : K⟮x⁻¹⟯ = K⟮x⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self K x))
    · apply adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self K x⁻¹)
  rw [fields] at independent
  have card := independent.fintype_card_le_finrank
  rw [Fintype.card_fin] at card
  rw [← rank]
  exact_mod_cast card

end AlgebraicCurve.Divisor
