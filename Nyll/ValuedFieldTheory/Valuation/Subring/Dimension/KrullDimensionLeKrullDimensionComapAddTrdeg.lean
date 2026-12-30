/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.RelSeries
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Tactic.Push
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Choose
import Nyll.ValuedFieldTheory.Valuation.Subring.Dimension.KrullDimensionEqKrullDimensionResidueValuationSubringAdd

/-!
# Bounding dimension by restriction of a valuation

In a finite chain of valuation overrings count the distinct restrictions
to a subfield. At every step where the restriction stays constant choose
a new unit of the larger ring. The largest step where two exponents
differ distinguishes the valuations of the corresponding monomials,
even after rescaling by base-field coefficients.
-/

@[expose] public section

namespace ValuationSubring
open Order

universe u v
variable {L : Type v} [Field L] {A : ValuationSubring L}

private abbrev Above (A : ValuationSubring L) := ↥(Set.Ici A)

private noncomputable def project (K : Type u) [Field K] [Algebra K L] (V : Above A) :
    Above (A.comap (algebraMap K L)) :=
  ⟨V.val.comap (algebraMap K L), fun _ hx ↦ V.property hx⟩

private theorem independent_separators (K : Type u) [Field K] [Algebra K L]
    (T : Finset (Above A)) (W : T → Above A) (x : T → Lˣ)
    (hstep : ∀ i : T, i.val < W i)
    (hbefore : ∀ i j : T, i < j → W i ≤ j.val)
    (hsame : ∀ i : T, project K i.val = project K (W i))
    (hx : ∀ i : T, x i ∈ (W i).val.unitGroup ∧ x i ∉ i.val.val.unitGroup) :
    AlgebraicIndependent K (fun i ↦ (x i : L)) := by
  classical
  let m (a : T →₀ ℕ) := ∏ i : T, (x i : L) ^ a i
  have hm (a : T →₀ ℕ) : m a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (x i).ne_zero
  have separate (a b : T →₀ ℕ) (hab : a ≠ b) (c : K) :
      A.valuation (algebraMap K L c * (m a / m b)) ≠ 1 := by
    intro he
    let D := Finset.univ.filter fun i : T ↦ a i ≠ b i
    have hn : D.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (⇑a : T → ℕ) ≠ ⇑b from
        fun h ↦ hab (Finsupp.ext (congrFun h)))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := D.max' hn
    let V := i.val.val
    let U := (W i).val
    have hV : A ≤ V := i.val.property
    have hVU : V ≤ U := (hstep i).le
    have cancel (j : T) (_ : j ∈ Finset.univ) (hj : j ≠ i) :
        V.valuation ((x j : L) ^ a j / (x j : L) ^ b j) = 1 := by
      by_cases hj' : a j = b j
      · rw [hj', div_self (pow_ne_zero _ (x j).ne_zero), map_one]
      have hji : j < i := (D.le_max' j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hj'⟩)).lt_of_ne hj
      have hu : x j ∈ V.unitGroup := unitGroup_le_unitGroup.mpr
        (show (W j).val ≤ V from hbefore j i hji) (hx j).1
      rw [map_div₀, map_pow, map_pow, (V.mem_unitGroup_iff _).mp hu, one_pow, one_pow, div_one]
    have hVeq := congrArg (A.mapOfLE V hV) he
    rw [mapOfLE_valuation_apply, map_one, map_mul] at hVeq
    unfold m at hVeq
    rw [← Finset.prod_div_distrib, map_prod, Finset.prod_eq_single_of_mem i
      (Finset.mem_univ i) cancel] at hVeq
    have hUeq := congrArg (V.mapOfLE U hVU) hVeq
    rw [map_mul, mapOfLE_valuation_apply, mapOfLE_valuation_apply, map_div₀, map_pow, map_pow,
      (U.mem_unitGroup_iff _).mp (hx i).1, one_pow, one_pow, div_one, mul_one, map_one] at hUeq
    have hr : V.comap (algebraMap K L) = U.comap (algebraMap K L) :=
      congrArg Subtype.val (hsame i)
    have hbase := (valuation_algebraMap_eq_one_iff_of_comap_eq hr c).mpr
      ((U.valuation_comap_isEquiv (algebraMap K L)).eq_one_iff_eq_one.mp hUeq)
    rw [hbase, one_mul, map_div₀, map_pow, map_pow] at hVeq
    have hv := (V.valuation.ne_zero_iff).mpr (x i).ne_zero
    have hne : V.valuation (x i : L) ≠ 1 := (V.mem_unitGroup_iff _).not.mp (hx i).2
    have hpow := (div_eq_one_iff_eq (pow_ne_zero _ hv)).mp hVeq
    have hz : (a i : ℤ) = (b i : ℤ) := by
      apply zpow_right_injective₀ (lt_of_le_of_ne zero_le hv.symm) hne
      dsimp only
      rw [zpow_natCast, zpow_natCast]
      exact hpow
    exact (Finset.mem_filter.mp (D.max'_mem hn)).2 (Int.ofNat_inj.mp hz)
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  let term (a : T →₀ ℕ) := algebraMap K L (p.coeff a) * m a
  have he : ∑ a ∈ p.support, term a = 0 := by
    rw [p.as_sum, map_sum] at hp
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _
      (fun i ↦ pow_zero (x i : L))] at hp
    exact hp
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hn
  have hne : A.valuation (term a) ≠ 0 := A.valuation.ne_zero_iff.mpr
    (mul_ne_zero ((map_ne_zero _).mpr (MvPolynomial.mem_support_iff.mp ha)) (hm a))
  obtain ⟨b, _, d, _, hbd, _, hd, heq⟩ :=
    A.valuation.exists_map_eq_of_map_sum_eq_zero (f := term) ha hne (by rw [he, map_zero])
  apply separate b d hbd (p.coeff b / p.coeff d)
  rw [map_div₀, div_mul_div_comm]
  change A.valuation (term b / term d) = 1
  rw [map_div₀, heq, div_self hd]

private theorem card_bound (K : Type u) [Field K] [Algebra K L] (S : Finset (Above A)) :
    ∃ d : ℕ, S.card ≤ (S.image (project K)).card + d ∧
      (d : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg K L) := by
  classical
  let repeatAt (V : Above A) := ∃ W ∈ S, V < W ∧ project K V = project K W
  let T := S.filter repeatAt
  let R := S.filter fun V ↦ ¬ repeatAt V
  have hinj : Set.InjOn (project K) (R : Set (Above A)) := by
    intro V hV W hW he
    rcases lt_trichotomy V W with h | h | h
    · exact ((Finset.mem_filter.mp hV).2 ⟨W, (Finset.mem_filter.mp hW).1, h, he⟩).elim
    · exact h
    · exact ((Finset.mem_filter.mp hW).2 ⟨V, (Finset.mem_filter.mp hV).1, h, he.symm⟩).elim
  refine ⟨T.card, ?_, ?_⟩
  · have hR : R.card ≤ (S.image (project K)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (Finset.image_mono _ (Finset.filter_subset _ _))
    have hc : T.card + R.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := repeatAt)
    rw [← hc, add_comm]
    convert Nat.add_le_add_right hR T.card using 3
    ext a
    simp only [Finset.mem_image]
  have pick (i : T) : ∃ W : Above A, i.val < W ∧ (∀ j : T, i < j → W ≤ j.val) ∧
      project K i.val = project K W := by
    obtain ⟨U, hU, hi, he⟩ := (Finset.mem_filter.mp i.property).2
    let B := S.filter fun V ↦ i.val < V
    have hu : U ∈ B := Finset.mem_filter.mpr ⟨hU, hi⟩
    have hn : B.Nonempty := ⟨U, hu⟩
    have hw := (Finset.mem_filter.mp (B.min'_mem hn)).2
    refine ⟨B.min' hn, hw, fun j hj ↦ B.min'_le j.val (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp j.property).1, hj⟩), ?_⟩
    have hmono : Monotone (project (A := A) K) := by
      intro X Y h
      have hXY : X.val ≤ Y.val := h
      change X.val.comap (algebraMap K L) ≤ Y.val.comap (algebraMap K L)
      exact fun _ hx ↦ hXY hx
    exact le_antisymm (hmono hw.le) ((hmono (B.min'_le U hu)).trans_eq he.symm)
  choose W hstep hbefore hsame using pick
  have choose_unit (i : T) : ∃ x : Lˣ, x ∈ (W i).val.unitGroup ∧ x ∉ i.val.val.unitGroup :=
    exists_mem_notMem_of_lt (unitGroup_strictMono (show i.val.val < (W i).val from hstep i))
  choose x hx using choose_unit
  have hi := independent_separators K T W x hstep hbefore hsame hx
  simpa only [Cardinal.mk_fintype, Fintype.card_coe, Cardinal.toENat_nat] using
    OrderHomClass.mono Cardinal.toENat hi.cardinalMk_le_trdeg

/-- Restriction of a valuation loses at most the transcendence degree in dimension. -/
theorem ringKrullDim_le_ringKrullDim_comap_add_trdeg
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L) :
    ringKrullDim A ≤ ringKrullDim (A.comap (algebraMap K L)) +
      (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) := by
  rw [overring_dimension, overring_dimension]
  change Order.krullDim A.Above ≤ Order.krullDim (A.comap (algebraMap K L)).Above + _
  refine iSup_le fun s ↦ ?_
  let S := Finset.univ.image s
  have hS : S.card = s.length + 1 := by
    rw [show S = Finset.univ.image s from rfl,
      Finset.card_image_of_injective _ s.strictMono.injective,
      Finset.card_univ, Fintype.card_fin]
  let T := S.image (project K)
  have ht : 0 < T.card := Finset.card_pos.mpr
    ((Finset.card_pos.mp (show 0 < S.card by omega)).image _)
  let e := T.orderEmbOfFin (show T.card = (T.card - 1) + 1 by omega)
  let t := LTSeries.mk (T.card - 1) e e.strictMono
  obtain ⟨d, hc, hd⟩ := card_bound K S
  change S.card ≤ T.card + d at hc
  have hlen : s.length ≤ (T.card - 1) + d := by omega
  calc
    (s.length : WithBot ℕ∞) ≤ (((T.card - 1) + d : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast hlen
    _ = (t.length : WithBot ℕ∞) + ((d : ℕ∞) : WithBot ℕ∞) := by
      rw [Nat.cast_add]
      rfl
    _ ≤ _ := add_le_add (Order.LTSeries.length_le_krullDim t) (WithBot.coe_mono hd)

end ValuationSubring
