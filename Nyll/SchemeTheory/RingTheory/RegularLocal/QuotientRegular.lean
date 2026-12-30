/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring.RingNF
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import StacksFrontier.RingTheory.RegularLocalRing.Criteria
public import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay

/-!
# Generators and dimension after dividing by a parameter
-/

@[expose] public section

universe u

open IsLocalRing

namespace RegularQuotientEngine

variable (R : Type u) [CommRing R]

theorem spanFinrank_maximalIdeal_quotient_succ_eq [IsRegularLocalRing R]
    {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  obtain ⟨hreg, hdim⟩ := quotient_isRegularLocalRing R x hx hx2
  have := hreg
  have h1 : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (R ⧸ Ideal.span {x}) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {x})
  have h2 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hcast : (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) =
      (((maximalIdeal R).spanFinrank : ℕ) : WithBot ℕ∞) := by
    push_cast
    rw [h1, hdim, ← h2]
  exact_mod_cast hcast

end RegularQuotientEngine

/-- A Noetherian local ring is regular if its quotient by a nonzerodivisor
in the maximal ideal is regular. -/
theorem SchemeTheory.isRegularLocalRing_of_quotient_span_singleton
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (hregular : IsSMulRegular R x)
    [IsRegularLocalRing (R ⧸ Ideal.span {x})] : IsRegularLocalRing R := by
  have hseq : RingTheory.Sequence.IsRegular R [x] :=
    RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
      (fun r hr => (List.mem_singleton.mp hr).symm ▸ hx)
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff R x).mpr hregular)
  apply isRegularLocalRing_of_isRegular R [x] hseq
  rw [Ideal.ofList_singleton]
  infer_instance

/-- The quotient by a parameter is regular local and its maximal ideal has one fewer generator. -/
theorem IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
    (R : Type*) [CommRing R] [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank :=
  ⟨(quotient_regular_of_param_avoiding_minimalPrimes R x hx hx2 hxmin).1,
    RegularQuotientEngine.spanFinrank_maximalIdeal_quotient_succ_eq R hx hx2⟩

/-- A uniformizer from a discrete valuation ring with a retraction cuts out a regular
local quotient of dimension one less. -/
theorem IsRegularLocalRing.quotient_span_singleton_map_of_leftInverse_of_irreducible
    {R A : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing A] [IsDomain A]
      [IsDiscreteValuationRing A]
    (i : A →+* R) (s : R →+* A) (hs : Function.Surjective s) (hsi : s.comp i = RingHom.id A)
    {ϖ : A} (hϖ : Irreducible ϖ) :
    ∃ _ : IsRegularLocalRing (R ⧸ Ideal.span {i ϖ}),
      (maximalIdeal (R ⧸ Ideal.span {i ϖ})).spanFinrank + 1 = (maximalIdeal R).spanFinrank ∧
        ringKrullDim (R ⧸ Ideal.span {i ϖ}) + 1 = ringKrullDim R := by
  have hxs : s (i ϖ) = ϖ := by rw [← RingHom.comp_apply, hsi, RingHom.id_apply]
  have hxm : i ϖ ∈ maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hϖ.not_isUnit (hxs ▸ hu.map s)
  have hxsq : i ϖ ∉ maximalIdeal R ^ 2 := by
    intro hx
    have hmap := Ideal.mem_map_of_mem s hx
    rw [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective s hs, hxs,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two] at hmap
    exact hϖ.not_isUnit (hϖ.squarefree ϖ hmap)
  obtain ⟨hreg, hdim⟩ := quotient_isRegularLocalRing R (i ϖ) hxm hxsq
  have : IsRegularLocalRing (R ⧸ Ideal.span {i ϖ}) := hreg
  exact ⟨hreg, RegularQuotientEngine.spanFinrank_maximalIdeal_quotient_succ_eq R hxm hxsq, hdim⟩

/-- For a surjection between regular local rings, the kernel needs one generator for each
unit of dimension lost. -/
theorem IsRegularLocalRing.spanFinrank_ker_add_ringKrullDim_eq
    {A B : Type*} [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsRegularLocalRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    ((RingHom.ker f).spanFinrank : WithBot ℕ∞) + ringKrullDim B = ringKrullDim A := by
  have hker : RingHom.ker (RingHom.id B) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp fun _ _ h => h
  have htfae := IsRegularLocalRing.exists_isRegular_ker_tfae (f := f) (g := RingHom.id B) hf
    (fun x => ⟨x, rfl⟩)
  have hdim := (htfae.out 4 2).mp (by
    simp only [hker, Submodule.spanFinrank_bot, Nat.cast_zero, add_zero])
  simpa only [RingHom.id_comp, add_comm] using hdim
