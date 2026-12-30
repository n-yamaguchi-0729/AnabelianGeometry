/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Regular.Free
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-!
# Domains and prime parameters from a regular system

This file supplies the algebraic fact needed by finite local root covers:
a Noetherian local ring admitting a regular sequence which generates its
maximal ideal is a domain, and every member of that regular system is prime.
No domain or primality conclusion is assumed.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open scoped Pointwise
open IsLocalRing
open RingTheory.Sequence

universe u

/-- A prime regular element in a local ring separated for its maximal-ideal
adic topology forces the ring to be a domain. -/
theorem isDomain_of_prime_isSMulRegular_of_isHausdorff_maximalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R]
    [IsHausdorff (maximalIdeal R) R]
    {p : R} (hp : Prime p) (hpreg : IsSMulRegular R p) : IsDomain R := by
  have hnotPow (a : R) (ha : a ≠ 0) :
      ∃ k : ℕ, a ∉ maximalIdeal R ^ k := by
    by_contra hall
    push Not at hall
    apply ha
    exact IsHausdorff.haus (I := maximalIdeal R) inferInstance a fun n ↦ by
      exact SModEq.zero.2 <| by
        simpa [Ideal.smul_top_eq_map] using hall n
  have hbot : (⊥ : Ideal R).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨bot_ne_top, ?_⟩
    intro a b hab
    simp only [Ideal.mem_bot] at hab ⊢
    by_contra hzero
    push Not at hzero
    obtain ⟨k, hak⟩ := hnotPow a hzero.1
    obtain ⟨l, hbl⟩ := hnotPow b hzero.2
    have hpMem : p ∈ maximalIdeal R := by
      rw [mem_maximalIdeal]
      exact hp.not_isUnit
    have hpow : ∀ k l : ℕ, ∀ a b : R, a * b = 0 →
        p ^ k ∣ a ∨ p ^ l ∣ b := by
      intro k
      induction k with
      | zero =>
          intro l a b hab
          exact Or.inl (by rw [pow_zero]; exact one_dvd _)
      | succ k ihK =>
          intro l
          induction l with
          | zero =>
              intro a b hab
              exact Or.inr (by rw [pow_zero]; exact one_dvd _)
          | succ l ihL =>
              intro a b hab
              have hpProd : p ∣ a * b := by rw [hab]; exact dvd_zero p
              rcases hp.dvd_mul.mp hpProd with hpa | hpb
              · obtain ⟨a', rfl⟩ := hpa
                have hab' : a' * b = 0 := by
                  apply hpreg.right_eq_zero_of_smul
                  simpa only [smul_eq_mul, mul_assoc] using hab
                rcases ihK (l + 1) a' b hab' with ha' | hb'
                · left
                  obtain ⟨c, hc⟩ := ha'
                  refine ⟨c, ?_⟩
                  rw [hc, pow_succ]
                  ac_rfl
                · exact Or.inr hb'
              · obtain ⟨b', rfl⟩ := hpb
                have hab' : a * b' = 0 := by
                  apply hpreg.right_eq_zero_of_smul
                  simpa only [smul_eq_mul, mul_comm, mul_left_comm,
                    mul_assoc] using hab
                rcases ihL a b' hab' with ha' | hb'
                · exact Or.inl ha'
                · right
                  obtain ⟨c, hc⟩ := hb'
                  refine ⟨c, ?_⟩
                  rw [hc, pow_succ]
                  ac_rfl
    rcases hpow k l a b hab with ha | hb
    · apply hak
      obtain ⟨c, rfl⟩ := ha
      exact (maximalIdeal R ^ k).mul_mem_right c
        (Ideal.pow_mem_pow hpMem k)
    · apply hbl
      obtain ⟨c, rfl⟩ := hb
      exact (maximalIdeal R ^ l).mul_mem_right c
        (Ideal.pow_mem_pow hpMem l)
  let : (⊥ : Ideal R).IsPrime := hbot
  exact IsDomain.of_bot_isPrime R

/-- In a Noetherian local ring, one prime regular element forces the zero
ideal to be prime.  Krull intersection rules out infinite divisibility by the
chosen element. -/
theorem isDomain_of_prime_isSMulRegular
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {p : R} (hp : Prime p) (hpreg : IsSMulRegular R p) : IsDomain R := by
  exact isDomain_of_prime_isSMulRegular_of_isHausdorff_maximalIdeal hp hpreg

/-- The length of a regular system generating the maximal ideal is the
Krull dimension of the local ring. -/
theorem regularSystem_length_eq_ringKrullDim
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ps : List R) (hreg : IsRegular R ps)
    (hgen : Ideal.ofList ps = maximalIdeal R) :
    ((ps.length : ℕ∞) : WithBot ℕ∞) = ringKrullDim R := by
  have hdim :=
    ringKrullDim_add_length_eq_ringKrullDim_of_isRegular ps hreg
  rw [hgen] at hdim
  let : Field (R ⧸ maximalIdeal R) :=
    Ideal.Quotient.field (maximalIdeal R)
  have hfieldDim : ringKrullDim (R ⧸ maximalIdeal R) = 0 :=
    ringKrullDim_eq_zero_of_field _
  rw [hfieldDim, zero_add] at hdim
  simpa using hdim

/-- A regular system which generates the maximal ideal makes its Noetherian
local ring regular local. -/
theorem isRegularLocalRing_of_regularSystem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ps : List R) (hreg : IsRegular R ps)
    (hgen : Ideal.ofList ps = maximalIdeal R) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hspan : (maximalIdeal R).spanFinrank ≤ ps.length := by
    rw [← hgen]
    exact Stacks.RegularLocalRing.QuasiRegular.spanFinrank_ofList_le ps
  calc
    ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
        (ps.length : WithBot ℕ∞) := by exact_mod_cast hspan
    _ = ringKrullDim R := by
      simpa only [WithBot.coe_natCast] using regularSystem_length_eq_ringKrullDim ps hreg hgen

/-- A regular system generating the maximal ideal makes a Noetherian local
ring a domain. -/
theorem isDomain_of_regularSystem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ps : List R) (hreg : IsRegular R ps)
    (hgen : Ideal.ofList ps = maximalIdeal R) : IsDomain R := by
  have : IsRegularLocalRing R := isRegularLocalRing_of_regularSystem ps hreg hgen
  exact IsRegularLocalRing.isDomain R

private theorem regularSystem_length_eq_spanFinrank
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {ps : List R} (hreg : IsRegular R ps)
    (hgen : Ideal.ofList ps = maximalIdeal R) :
    ps.length = (maximalIdeal R).spanFinrank := by
  have h := (regularSystem_length_eq_ringKrullDim ps hreg hgen).trans
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  exact_mod_cast h

private theorem regularSystem_prefix
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (xs ys : List R)
    (hreg : IsRegular R (xs ++ ys))
    (hgen : Ideal.ofList (xs ++ ys) = maximalIdeal R) :
    IsRegularLocalRing (R ⧸ Ideal.ofList xs) ∧
      ringKrullDim (R ⧸ Ideal.ofList xs) + xs.length = ringKrullDim R := by
  have : IsRegularLocalRing R := isRegularLocalRing_of_regularSystem _ hreg hgen
  have hlen := regularSystem_length_eq_spanFinrank hreg hgen
  have hle : xs.length ≤ (xs ++ ys).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have h :=
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    R).1 (xs ++ ys) hgen hlen).2 xs.length hle
  rw [List.take_append_of_le_length (le_refl xs.length), List.take_length] at h
  exact h

/-- A single quotient by an initial segment of a regular system is again a
regular local domain.  No normality of any intermediate quotient is used. -/
theorem quotientPrefix_geometry_of_regularSystem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (xs ys : List R)
    (hreg : IsRegular R (xs ++ ys))
    (hgen : Ideal.ofList (xs ++ ys) = maximalIdeal R) :
    IsDomain (R ⧸ Ideal.ofList xs) ∧
      IsRegularLocalRing (R ⧸ Ideal.ofList xs) := by
  have h := (regularSystem_prefix xs ys hreg hgen).1
  exact ⟨IsRegularLocalRing.isDomain _, h⟩

/-- The Krull dimension of the direct prefix quotient is the length of the
remaining regular system. -/
theorem quotientPrefix_ringKrullDim_eq_length_of_regularSystem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (xs ys : List R)
    (hreg : IsRegular R (xs ++ ys))
    (hgen : Ideal.ofList (xs ++ ys) = maximalIdeal R) :
    ringKrullDim (R ⧸ Ideal.ofList xs) =
      ((ys.length : ℕ∞) : WithBot ℕ∞) := by
  have hdim := (regularSystem_prefix xs ys hreg hgen).2
  rw [← regularSystem_length_eq_ringKrullDim _ hreg hgen, List.length_append,
    Nat.add_comm xs.length ys.length, Nat.cast_add, WithBot.coe_add,
    WithBot.coe_natCast xs.length] at hdim
  exact ENat.WithBot.add_natCast_cancel.mp hdim

/-- Stacks 00NQ makes a dimension-sized generating list of the maximal
ideal into a regular sequence. -/
theorem isRegular_of_generators_of_dimension_length
    {R : Type u} [CommRing R] [IsRegularLocalRing R] (xs : List R)
    (hgen : Ideal.ofList xs = maximalIdeal R)
    (hdim : ringKrullDim R = (xs.length : WithBot ℕ∞)) :
    IsRegular R xs := by
  have hlen : xs.length = (maximalIdeal R).spanFinrank := by
    exact_mod_cast ((IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hdim).symm
  exact ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    R).1 xs hgen hlen).1

private theorem regularSystem_quotientMap
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (xs ys : List R)
    (hreg : IsRegular R (xs ++ ys))
    (hgen : Ideal.ofList (xs ++ ys) = maximalIdeal R) :
    let q := Ideal.Quotient.mk (Ideal.ofList xs)
    IsRegular (R ⧸ Ideal.ofList xs) (ys.map q) ∧
      Ideal.ofList (ys.map q) = (maximalIdeal R).map q := by
  intro q
  let S := R ⧸ Ideal.ofList xs
  let : IsRegularLocalRing S := (regularSystem_prefix xs ys hreg hgen).1
  have hgenMap : Ideal.ofList (ys.map q) = (maximalIdeal R).map q := by
    have hmapXs : Ideal.ofList (xs.map q) = ⊥ := by
      rw [← Ideal.map_ofList]
      exact Ideal.map_quotient_self _
    rw [← hgen, Ideal.map_ofList, List.map_append, Ideal.ofList_append,
      hmapXs, bot_sup_eq]
  refine ⟨isRegular_of_generators_of_dimension_length _ ?_ ?_, hgenMap⟩
  · exact hgenMap.trans (IsLocalRing.map_maximalIdeal_of_surjective q
      Ideal.Quotient.mk_surjective)
  · rw [List.length_map]
    simpa only [WithBot.coe_natCast] using
      quotientPrefix_ringKrullDim_eq_length_of_regularSystem xs ys hreg hgen

/-- Removing the first member of a regular system leaves a regular system in
the quotient, still generating its maximal ideal. -/
theorem regularSystem_quotientHead
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {p : R} {ps : List R}
    (hreg : IsRegular R (p :: ps))
    (hgen : Ideal.ofList (p :: ps) = maximalIdeal R) :
    let I : Ideal R := Ideal.span {p}
    let S := R ⧸ I
    IsRegular S (ps.map (Ideal.Quotient.mk I)) ∧
      Ideal.ofList (ps.map (Ideal.Quotient.mk I)) =
        (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  have h := regularSystem_quotientMap [p] ps hreg hgen
  rw [Ideal.ofList_singleton] at h
  exact h

/-- Quotienting by an initial segment of a regular system leaves the mapped
tail as a regular system generating the quotient maximal ideal.

Unlike iterating `regularSystem_quotientHead`, this theorem presents the
result directly over the single quotient by `Ideal.ofList xs`. -/
theorem regularSystem_quotientPrefix
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (xs ys : List R)
    (hreg : IsRegular R (xs ++ ys))
    (hgen : Ideal.ofList (xs ++ ys) = maximalIdeal R) :
    let I : Ideal R := Ideal.ofList xs
    let hI : I ≤ maximalIdeal R := by
      calc
        I ≤ Ideal.ofList (xs ++ ys) := by
          rw [Ideal.ofList_append]
          exact le_sup_left
        _ = maximalIdeal R := hgen
    let S := R ⧸ I
    let : Nontrivial S :=
      Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
    let : IsLocalRing S :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective
    IsRegular S (ys.map (Ideal.Quotient.mk I)) ∧
      Ideal.ofList (ys.map (Ideal.Quotient.mk I)) = maximalIdeal S := by
  intro I hI S nontrivialS localS
  let : Nontrivial S := nontrivialS
  let : IsLocalRing S := localS
  have h := regularSystem_quotientMap xs ys hreg hgen
  exact ⟨h.1, h.2.trans (IsLocalRing.map_maximalIdeal_of_surjective
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective)⟩

/-- If precisely two parameters remain, the direct prefix quotient supplies
the regular local domain of dimension two needed by punctured purity. -/
theorem quotientPrefix_geometry_dimension_two_of_regularSystem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (xs : List R) (y z : R)
    (hreg : IsRegular R (xs ++ [y, z]))
    (hgen : Ideal.ofList (xs ++ [y, z]) = maximalIdeal R) :
    IsDomain (R ⧸ Ideal.ofList xs) ∧
      IsRegularLocalRing (R ⧸ Ideal.ofList xs) ∧
      ringKrullDim (R ⧸ Ideal.ofList xs) =
        ((2 : ℕ∞) : WithBot ℕ∞) := by
  refine ⟨(quotientPrefix_geometry_of_regularSystem
    xs [y, z] hreg hgen).1, ?_⟩
  refine ⟨(quotientPrefix_geometry_of_regularSystem
    xs [y, z] hreg hgen).2, ?_⟩
  simpa using
    (quotientPrefix_ringKrullDim_eq_length_of_regularSystem
      xs [y, z] hreg hgen)

/-- Quotienting by any member of a regular system again gives a regular local
domain.  This packages the divisor geometry needed after a root construction. -/
theorem quotient_geometry_of_mem_regularSystem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ps : List R} (hreg : IsRegular R ps)
    (hgen : Ideal.ofList ps = maximalIdeal R)
    {p : R} (hp : p ∈ ps) :
    IsDomain (R ⧸ Ideal.span {p}) ∧
      IsRegularLocalRing (R ⧸ Ideal.span {p}) := by
  classical
  let qs := ps.erase p
  have hperm : ps.Perm (p :: qs) := List.perm_cons_erase hp
  have hreg' : IsRegular R (p :: qs) :=
    IsLocalRing.isRegular_of_perm hreg hperm
  have hgen' : Ideal.ofList (p :: qs) = maximalIdeal R :=
    (Ideal.ofList_eq_of_perm hperm).symm.trans hgen
  have h := quotientPrefix_geometry_of_regularSystem [p] qs hreg' hgen'
  rw [Ideal.ofList_singleton] at h
  exact h

/-- Every member of a regular system generating the maximal ideal is prime. -/
theorem prime_of_mem_regularSystem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ps : List R} (hreg : IsRegular R ps)
    (hgen : Ideal.ofList ps = maximalIdeal R)
    {p : R} (hp : p ∈ ps) : Prime p := by
  have : IsRegularLocalRing R := isRegularLocalRing_of_regularSystem ps hreg hgen
  exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen
    (regularSystem_length_eq_spanFinrank hreg hgen) hp

end EtaleFundamentalGroups.Kummer

end
