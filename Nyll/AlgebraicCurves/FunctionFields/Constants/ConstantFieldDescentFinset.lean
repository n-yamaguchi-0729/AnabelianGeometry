/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField

/-!
# Descent with prescribed elements

Adjoin the prescribed points together with field generators. Each generator contributes one
algebraic equation, so the rational functions occurring in all the equations can be defined
over a single countable algebraically closed subfield.
-/

@[expose] public section

namespace AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldDescent_finset

open Polynomial IntermediateField Cardinal

universe u v

namespace W7XDesc

theorem nonempty_ringHom_complex (k : Type u) [Field k] [CharZero k] [Countable k] :
    Nonempty (k →+* ℂ) := by
  classical
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis ℚ ℂ
  have ub : ℵ₀ < #ℂ := Cardinal.mk_complex.symm ▸ Cardinal.aleph0_lt_continuum
  have large : ℵ₀ < #T :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hT
      Cardinal.mk_le_aleph0 ub) ▸ ub
  have bound : Cardinal.lift.{0} #B ≤ Cardinal.lift.{u} #T :=
    (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0).trans
      (Cardinal.aleph0_le_lift.mpr large.le)
  obtain ⟨i⟩ := Cardinal.lift_mk_le'.mp bound
  let L := IntermediateField.adjoin ℚ (Set.range ((↑) : B → k))
  let M := IntermediateField.adjoin ℚ (Set.range (((↑) : T → ℂ) ∘ i))
  let : Algebra ℚ (FractionRing (MvPolynomial B ℚ)) := OreLocalization.instAlgebra
  let e : L ≃+* M := hB.1.aevalEquivField.toRingEquiv.symm.trans
    (hT.1.comp i i.injective).aevalEquivField.toRingEquiv
  let : Algebra L ℂ := ((algebraMap M ℂ).comp e.toRingHom).toAlgebra
  have : Algebra.IsAlgebraic L k := hB.isAlgebraic_field
  have : Module.IsTorsionFree L ℂ := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro r m
    rw [Algebra.smul_def, mul_eq_zero, map_eq_zero_iff _ (algebraMap L ℂ).injective]
    exact id
  exact ⟨(IsAlgClosed.lift (R := L) (S := k) (M := ℂ)).toRingHom⟩

theorem isAlgebraic_of_rational_relation {k Φ : Type*} [Field k] [Field Φ] [Algebra k Φ]
    (x y : Φ) (J : Finset ℕ) (r s : ℕ → k[X])
    (hrel : ∑ j ∈ J, (aeval x (r j) / aeval x (s j)) * y ^ j = 0)
    (hne : ∃ j ∈ J, aeval x (r j) / aeval x (s j) ≠ 0) :
    IsAlgebraic k⟮x⟯ y := by
  classical
  let a (i : ℕ) : k⟮x⟯ :=
    ⟨aeval x (r i) / aeval x (s i), (mem_adjoin_simple_iff _ _).mpr ⟨r i, s i, rfl⟩⟩
  refine ⟨∑ i ∈ J, monomial i (a i), ?_, ?_⟩
  · obtain ⟨j, hj, h⟩ := hne
    intro hz
    have he := congrArg (fun p : k⟮x⟯[X] => p.coeff j) hz
    simp only [finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq,
      ite_eq_left hj, coeff_zero] at he
    exact h (congrArg (algebraMap k⟮x⟯ Φ) he |>.trans (map_zero _))
  · simp only [map_sum, aeval_monomial]
    exact hrel

/-- Adjoining any finite family of algebraic elements over the parameter field gives a
finite extension even when we view the parameter inside the resulting field. -/
private theorem finite_model {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) (S : Set F) [Finite S]
    (hS : ∀ z ∈ S, IsIntegral k⟮x⟯ z) :
    ∃ x₀ : IntermediateField.adjoin k (insert x S), (x₀ : F) = x ∧ Transcendental k x₀ ∧
      FiniteDimensional k⟮x₀⟯ (IntermediateField.adjoin k (insert x S)) := by
  rw [← Set.singleton_union, ← adjoin_adjoin_left]
  let A := k⟮x⟯
  let E := IntermediateField.adjoin A S
  let M := E.restrictScalars k
  let x₀ : M := ⟨x, E.algebraMap_mem (⟨x, mem_adjoin_simple_self k x⟩ : A)⟩
  refine ⟨x₀, rfl, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff (R := k) (S := M) (A := F)
      (algebraMap M F).injective).mp hx
  · let : Algebra A M := (algebraMap A E).toAlgebra
    have lands : ∀ z : A, algebraMap A M z ∈ k⟮x₀⟯ := by
      intro z
      apply (IntermediateField.mem_lift (E := k⟮x₀⟯) (algebraMap A M z)).mp
      rw [lift_adjoin_simple]
      exact z.property
    let : Algebra A k⟮x₀⟯ := ((algebraMap A M).codRestrict k⟮x₀⟯.toSubring lands).toAlgebra
    have : IsScalarTower A k⟮x₀⟯ M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FiniteDimensional A M := IntermediateField.finiteDimensional_adjoin hS
    exact Module.Finite.of_restrictScalars_finite A k⟮x₀⟯ M

theorem descent_abstract {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x y : F} (hx : Transcendental k x) (J : Finset ℕ) (r s : ℕ → k[X])
    (hrel : ∑ j ∈ J, (aeval x (r j) / aeval x (s j)) * y ^ j = 0)
    (hne : ∃ j ∈ J, aeval x (r j) / aeval x (s j) ≠ 0) :
    ∃ x₀ : k⟮x, y⟯, (x₀ : F) = x ∧ Transcendental k x₀ ∧
      FiniteDimensional k⟮x₀⟯ k⟮x, y⟯ := by
  refine finite_model hx {y} ?_
  intro z h
  rw [Set.mem_singleton_iff.mp h]
  exact (isAlgebraic_of_rational_relation x y J r s hrel hne).isIntegral

theorem aeval_mem_of_lift {K₀ K F : Type*} [Field K₀] [Field K] [Field F] [Algebra K₀ K]
    [Algebra K F] [Algebra K₀ F] [IsScalarTower K₀ K F]
    {M : IntermediateField K₀ F} {x : F} (hx : x ∈ M) {p : K[X]}
    (hp : ∃ p₀ : K₀[X], p₀.map (algebraMap K₀ K) = p) : aeval x p ∈ M := by
  obtain ⟨q, rfl⟩ := hp
  rw [aeval_map_algebraMap]
  have h : Algebra.adjoin K₀ ({x} : Set F) ≤ M.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h ⟨q, rfl⟩

/-- Enclose countably many constants in a countable algebraically closed field. -/
theorem countable_constants (K : Type*) [Field K] [IsAlgClosed K]
    (C : Set K) (hC : C.Countable) :
    ∃ (L : Subfield K) (k : IntermediateField L K), IsAlgClosed k ∧ Countable k ∧
      C ⊆ (k : Set K) := by
  have : Countable C := hC.to_subtype
  let L := Subfield.closure C
  have : Countable L :=
    Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max C).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))
  let k := algebraicClosure L K
  refine ⟨L, k, IsAlgClosure.isAlgClosed L, Cardinal.mk_le_aleph0_iff.mp ?_, fun i hi => ?_⟩
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max L k).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  · exact k.algebraMap_mem (⟨_, Subfield.subset_closure hi⟩ : L)

/-- The finite generators can be chosen before the constant field. This allows the images
of the generators to be prescribed as part of another descent problem. -/
theorem exists_model_data {K F : Type*} [Field K] [Field F] [Algebra K F]
    {x : F} (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (t : Set F)
    (ht : t.Finite) :
    ∃ (G : Set F) (C : Set K), t ⊆ G ∧ G.Finite ∧ C.Countable ∧
      ∀ (L : Subfield K) (k : IntermediateField L K), C ⊆ (k : Set K) →
        let M := IntermediateField.adjoin k G
        (∃ u : M, Transcendental k u ∧ FiniteDimensional k⟮u⟯ M) ∧
          IntermediateField.adjoin K (Set.range (algebraMap M F)) = ⊤ := by
  classical
  have : Algebra.EssFiniteType K F :=
    AlgebraicCurve.essFiniteType_of_finiteDimensional_adjoin_simple hfin
  obtain ⟨s, hs⟩ := IntermediateField.fg_top K F
  let g := s ∪ ht.toFinset
  have : FiniteDimensional K⟮x⟯ F := hfin
  have eqns : ∀ z : g, ∃ q : K⟮x⟯[X], q ≠ 0 ∧ aeval (z : F) q = 0 :=
    fun z => (IsIntegral.of_finite K⟮x⟯ (z : F)).isAlgebraic
  choose q hn hz using eqns
  have repr : ∀ (z : g) (j : ℕ), ∃ r d : K[X],
      ((q z).coeff j : F) = aeval x r / aeval x d :=
    fun z j => (mem_adjoin_simple_iff (F := K) _).mp ((q z).coeff j).property
  choose r d hd using repr
  let a (i : g × ℕ × Bool × ℕ) :=
    (if i.2.2.1 then r i.1 i.2.1 else d i.1 i.2.1).coeff i.2.2.2
  refine ⟨insert x (g : Set F), Set.range a, ?_, g.finite_toSet.insert x,
    Set.countable_range a, ?_⟩
  · exact fun z h => Set.mem_insert_of_mem x (Finset.mem_union_right _ (ht.mem_toFinset.mpr h))
  intro L k hC
  have ha : ∀ i, a i ∈ k := fun i => hC (Set.mem_range_self i)
  have hcoef (z : g) (j : ℕ) : ((q z).coeff j : F) ∈ k⟮x⟯ := by
    rw [hd]
    refine div_mem (aeval_mem_of_lift (mem_adjoin_simple_self k x) ?_)
      (aeval_mem_of_lift (mem_adjoin_simple_self k x) ?_)
    · rw [← Polynomial.mem_lifts, lifts_iff_coeff_lifts]
      exact fun i => ⟨⟨_, ha (z, j, true, i)⟩, rfl⟩
    · rw [← Polynomial.mem_lifts, lifts_iff_coeff_lifts]
      exact fun i => ⟨⟨_, ha (z, j, false, i)⟩, rfl⟩
  have integral : ∀ z ∈ (g : Set F), IsIntegral k⟮x⟯ z := by
    intro z h
    let w : g := ⟨z, h⟩
    let Q := (q w).map (algebraMap K⟮x⟯ F)
    have hl : Q ∈ Polynomial.lifts (algebraMap k⟮x⟯ F) := by
      refine (lifts_iff_coeff_lifts Q).mpr fun j => ⟨⟨_, hcoef w j⟩, ?_⟩
      exact (coeff_map (p := q w) (algebraMap K⟮x⟯ F) j).symm
    rw [Polynomial.mem_lifts] at hl
    obtain ⟨p, hp⟩ := hl
    apply IsAlgebraic.isIntegral
    refine ⟨p, ?_, ?_⟩
    · intro he
      rw [he, Polynomial.map_zero] at hp
      exact hn w ((Polynomial.map_injective _ (algebraMap K⟮x⟯ F).injective)
        (hp.symm.trans (Polynomial.map_zero _).symm))
    · rw [← aeval_map_algebraMap F z p, hp]
      exact (aeval_map_algebraMap F z (q w)).trans (hz w)
  let M := IntermediateField.adjoin k (insert x (g : Set F))
  obtain ⟨x₀, -, htr, hdim⟩ := finite_model (hx.of_tower_top k) (g : Set F) integral
  have cover : (g : Set F) ⊆ Set.range (algebraMap M F) :=
    fun z h => ⟨⟨z, subset_adjoin k _ (Set.mem_insert_of_mem x h)⟩, rfl⟩
  refine ⟨⟨x₀, htr, hdim⟩, ?_⟩
  rw [eq_top_iff, ← hs]
  exact adjoin.mono K _ _ fun _ h => cover (Finset.mem_union_left _ h)

theorem core (K : Type u) (F : Type v) [Field K] [Field F]
    [Algebra K F] [IsAlgClosed K] [CharZero K]
    {x : F} (hx : Transcendental K x) (hfin : FiniteDimensional K⟮x⟯ F) (t : Finset F) :
    ∃ (K₀ : Type u) (F₀ : Type v) (_ : Field K₀) (_ : Field F₀)
      (_ : Algebra K₀ F₀) (_ : Algebra K₀ K) (_ : Algebra F₀ F) (_ : Algebra K₀ F)
      (_ : IsScalarTower K₀ K F) (_ : IsScalarTower K₀ F₀ F) (_ : Algebra K₀ ℂ)
      (_ : IsAlgClosed K₀) (_ : Countable K₀) (_ : CharZero K₀),
      (∃ x₀ : F₀, Transcendental K₀ x₀ ∧ FiniteDimensional K₀⟮x₀⟯ F₀) ∧
      IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤ ∧
      (↑t : Set F) ⊆ Set.range (algebraMap F₀ F) := by
  obtain ⟨G, C, ht, -, hC, hmodel⟩ := exists_model_data hx hfin t t.finite_toSet
  obtain ⟨L, k, hk, hc, hsub⟩ := countable_constants K C hC
  have : CharZero k := inferInstance
  obtain ⟨e⟩ := nonempty_ringHom_complex k
  obtain ⟨hfg, hgen⟩ := hmodel L k hsub
  refine ⟨k, IntermediateField.adjoin k G, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e.toAlgebra,
    hk, hc, inferInstance, hfg, hgen, ?_⟩
  exact fun z h => ⟨⟨z, subset_adjoin k G (ht h)⟩, rfl⟩

end W7XDesc

open AlgebraicCurve

theorem _root_.AlgebraicCurve.exists_constantFieldDescent_finset (K : Type u) (F : Type v)
    [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    [IsCurveOver K F] (t : Finset F) :
    ∃ (K₀ : Type u) (F₀ : Type v) (_ : Field K₀) (_ : Field F₀)
      (_ : Algebra K₀ F₀) (_ : Algebra K₀ K) (_ : Algebra F₀ F) (_ : Algebra K₀ F)
      (_ : IsScalarTower K₀ K F) (_ : IsScalarTower K₀ F₀ F) (_ : Algebra K₀ ℂ)
      (_ : IsAlgClosed K₀) (_ : Countable K₀) (_ : IsCurveOver K₀ F₀),
      (∃ x : F₀, Transcendental K₀ x ∧
        FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀) ∧
      IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤ ∧
      (↑t : Set F) ⊆ Set.range (algebraMap F₀ F) := by
  obtain ⟨x, htr, hd⟩ := hfg
  obtain ⟨k, M, _, _, _, _, _, _, _, _, e, _, _, _, ⟨u, hu, hf⟩, hgen, hmem⟩ :=
    W7XDesc.core K F htr hd t
  have : PerfectField k := PerfectField.ofCharZero
  exact ⟨k, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, e, inferInstance, inferInstance,
    isCurveOver_of_transcendental_of_perfectField hu hf, ⟨u, hu, hf⟩, hgen, hmem⟩

end AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldDescent_finset
