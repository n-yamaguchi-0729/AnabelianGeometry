/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.RegularSystem
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.IteratedRegularity
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.IteratedHeightOne

/-!
# Regular systems on full iterated local root covers

This file upgrades regular-locality of the finite diagonal root cover to the
stronger geometry needed branch by branch: its explicit root-and-parameter
list is a regular system generating the maximal ideal.  Hence the full cover
is a domain, every indexed root and every remaining parameter is prime, and
the quotient by any such divisor is a regular local domain.

All recursive typeclass structures remain local to proofs.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open IsLocalRing
open RingTheory.Sequence

universe u

/-- The explicit parameter list on a full positive iterated root cover is a
regular system generating the target maximal ideal. -/
theorem iteratedLocalRootCoverParameterList_regularSystem
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    let B := iteratedRadical A r n a
    let bs := iteratedLocalRootCoverParameterList A n a rs
    let _ : IsLocalRing B := isLocalRing_iteratedRadical n a hn (fun i => by
      rw [← hgen]
      exact Ideal.subset_span
        (List.mem_append_left rs (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    IsRegular B bs ∧ Ideal.ofList bs = maximalIdeal B := by
  intro B bs localB
  have : IsRegularLocalRing B :=
    isRegularLocalRing_iteratedRadical_of_regular_parameters n a rs hn hreg hgen
  have hgenB : Ideal.ofList bs = maximalIdeal B :=
    ideal_ofList_iteratedLocalRootCoverParameterList_eq_maximalIdeal n a rs hn hgen
  exact ⟨isRegular_of_generators_of_dimension_length bs hgenB
    (iteratedLocalRootCoverParameterList_length_eq_ringKrullDim n a rs hn hreg hgen), hgenB⟩

/-- Every indexed root occurs in the final regular parameter list. -/
theorem iteratedRadicalRoot_mem_parameterList
    {A : Type u} [CommRing A] {r : ℕ}
    (n : Fin r → ℕ) (a : Fin r → A) (rs : List A) (i : Fin r) :
    iteratedRadicalRoot A n a i ∈
      iteratedLocalRootCoverParameterList A n a rs := by
  rw [iteratedLocalRootCoverParameterList]
  simp only [List.mem_reverse]
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let f : T[X] :=
        X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [iteratedRadicalRoot_last]
        change AdjoinRoot.root f ∈
          (iteratedLocalRootCoverConstructionList A
            (Fin.init n) (Fin.init a) rs).map (AdjoinRoot.of f) ++
              [AdjoinRoot.root f]
        exact List.mem_append_right _
          (List.mem_singleton_self (AdjoinRoot.root f))
      · simp only [iteratedRadicalRoot_castSucc]
        change AdjoinRoot.of f
            (iteratedRadicalRoot A (Fin.init n) (Fin.init a) j) ∈
          (iteratedLocalRootCoverConstructionList A
            (Fin.init n) (Fin.init a) rs).map (AdjoinRoot.of f) ++
              [AdjoinRoot.root f]
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨_, ih (Fin.init n) (Fin.init a) j, rfl⟩)

/-- Every remaining base parameter occurs, via the algebra map, in the final
regular parameter list. -/
theorem algebraMap_mem_iteratedLocalRootCoverParameterList
    {A : Type u} [CommRing A] {r : ℕ}
    (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    {x : A} (hx : x ∈ rs) :
    algebraMap A (iteratedRadical A r n a) x ∈
      iteratedLocalRootCoverParameterList A n a rs := by
  rw [iteratedLocalRootCoverParameterList]
  simp only [List.mem_reverse]
  induction rs with
  | nil => cases hx
  | cons y ys ih =>
      rw [iteratedLocalRootCoverConstructionList_cons]
      simp only [List.mem_cons] at hx ⊢
      rcases hx with hxy | hx
      · left
        rw [hxy]
      · exact Or.inr (ih hx)

/-- Full source-produced geometry of a positive iterated local root cover.
Every member of the final root-and-parameter system is a prime regular
divisor, and its quotient is a regular local domain. -/
theorem iteratedRadical_regularSystem_geometry
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    let B := iteratedRadical A r n a
    let bs := iteratedLocalRootCoverParameterList A n a rs
    let _ : IsLocalRing B := isLocalRing_iteratedRadical n a hn (fun i => by
      rw [← hgen]
      exact Ideal.subset_span
        (List.mem_append_left rs (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    IsNoetherianRing B ∧ IsDomain B ∧ IsRegularLocalRing B ∧
      IsRegular B bs ∧ Ideal.ofList bs = maximalIdeal B ∧
      (∀ p ∈ bs, Prime p) ∧
      (∀ p ∈ bs,
        IsDomain (B ⧸ Ideal.span {p}) ∧
          IsRegularLocalRing (B ⧸ Ideal.span {p})) := by
  intro B bs localB
  let : Module.Finite A B := finite_iteratedRadical n a hn
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have hsystem := iteratedLocalRootCoverParameterList_regularSystem
    n a rs hn hreg hgen
  have hdomain : IsDomain B :=
    isDomain_of_regularSystem _ hsystem.1 hsystem.2
  let : IsDomain B := hdomain
  have hregularLocal : IsRegularLocalRing B :=
    isRegularLocalRing_of_regularSystem _ hsystem.1 hsystem.2
  refine ⟨inferInstance, hdomain, hregularLocal, hsystem.1, hsystem.2,
    ?_, ?_⟩
  · intro p hp
    exact prime_of_mem_regularSystem hsystem.1 hsystem.2 hp
  · intro p hp
    exact quotient_geometry_of_mem_regularSystem hsystem.1 hsystem.2 hp

/-- The full positive iterated root cover is a domain, produced solely from
the strict-normal-crossings regular parameter system. -/
theorem isDomain_iteratedRadical_of_regular_parameters
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    IsDomain (iteratedRadical A r n a) := by
  exact (iteratedRadical_regularSystem_geometry n a rs hn hreg hgen).2.1

/-- Every indexed final root is prime, and its quotient is a regular local
domain. -/
theorem iteratedRadicalRoot_geometry_of_regular_parameters
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    let B := iteratedRadical A r n a
    let _ : IsLocalRing B := isLocalRing_iteratedRadical n a hn (fun i => by
      rw [← hgen]
      exact Ideal.subset_span
        (List.mem_append_left rs (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    ∀ i,
      Prime (iteratedRadicalRoot A n a i) ∧
        IsDomain (B ⧸ Ideal.span {iteratedRadicalRoot A n a i}) ∧
        IsRegularLocalRing
          (B ⧸ Ideal.span {iteratedRadicalRoot A n a i}) := by
  intro B localB
  obtain ⟨_, _, _, _, _, hprime, hquot⟩ :=
    iteratedRadical_regularSystem_geometry n a rs hn hreg hgen
  intro i
  have hi := iteratedRadicalRoot_mem_parameterList n a rs i
  exact ⟨hprime _ hi, (hquot _ hi).1, (hquot _ hi).2⟩

/-- If the selected stage has exponent one, its indexed root is the mapped
base radicand.  Thus rooting all other branches preserves the selected mapped
divisor as a prime with regular-local domain quotient. -/
theorem iteratedRadicalMappedRadicand_geometry_of_exponent_one
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A)
    (i : Fin r) (hi : n i = 1) :
    let B := iteratedRadical A r n a
    let _ : IsLocalRing B := isLocalRing_iteratedRadical n a hn (fun j => by
      rw [← hgen]
      exact Ideal.subset_span
        (List.mem_append_left rs (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    Prime (algebraMap A B (a i)) ∧
      IsDomain (B ⧸ Ideal.span {algebraMap A B (a i)}) ∧
      IsRegularLocalRing (B ⧸ Ideal.span {algebraMap A B (a i)}) := by
  intro B localB
  have hroot :=
    iteratedRadicalRoot_geometry_of_regular_parameters n a rs hn hreg hgen i
  have heq : iteratedRadicalRoot A n a i = algebraMap A B (a i) := by
    have hpow := iteratedRadicalRoot_pow n a i
    rw [hi] at hpow
    simpa using hpow
  rw [← heq]
  exact hroot

/-- Every remaining base parameter is prime in the final root cover, and its
quotient is a regular local domain. -/
theorem iteratedRadicalRemainingParameter_geometry
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    let B := iteratedRadical A r n a
    let _ : IsLocalRing B := isLocalRing_iteratedRadical n a hn (fun i => by
      rw [← hgen]
      exact Ideal.subset_span
        (List.mem_append_left rs (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    ∀ x ∈ rs,
      Prime (algebraMap A B x) ∧
        IsDomain (B ⧸ Ideal.span {algebraMap A B x}) ∧
        IsRegularLocalRing (B ⧸ Ideal.span {algebraMap A B x}) := by
  intro B localB
  obtain ⟨_, _, _, _, _, hprime, hquot⟩ :=
    iteratedRadical_regularSystem_geometry n a rs hn hreg hgen
  intro x hx
  have hx' := algebraMap_mem_iteratedLocalRootCoverParameterList n a rs hx
  exact ⟨hprime _ hx', (hquot _ hx').1, (hquot _ hx').2⟩

end EtaleFundamentalGroups.Kummer

end
