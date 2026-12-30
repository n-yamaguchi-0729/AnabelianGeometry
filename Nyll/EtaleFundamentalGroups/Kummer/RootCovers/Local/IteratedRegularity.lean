/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Iterated
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Regularity
import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-!
# Regularity of finite iterated local Kummer root covers

This file treats a finite diagonal root cover all at once.  Starting from a
regular parameter list consisting of the radicands followed by the remaining
parameters, it tracks the images of all adjoined roots and remaining
parameters in the final ring.  That list generates the final maximal ideal
and has unchanged length.  Finite faithful integrality then supplies the
dimension lower bound needed for the embedding-dimension criterion for a
regular local ring.

The recursive local-ring and module structures are installed only inside
proofs.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open IsLocalRing

universe u

/-- The roots adjoined so far, mapped into the final iterated radical. -/
def iteratedLocalRootCoverRoots
    (A : Type u) [CommRing A] :
    (r : ℕ) → (n : Fin r → ℕ) → (a : Fin r → A) →
      List (iteratedRadical A r n a)
  | 0, _, _ => []
  | r + 1, n, a =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let f : T[X] :=
        X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))
      (iteratedLocalRootCoverRoots A r (Fin.init n) (Fin.init a)).map
          (AdjoinRoot.of f) ++
        [AdjoinRoot.root f]

/--
The construction-order list: remaining parameters first, followed by roots in
the order in which they were adjoined.
-/
def iteratedLocalRootCoverConstructionList
    (A : Type u) [CommRing A] :
    {r : ℕ} → (n : Fin r → ℕ) → (a : Fin r → A) →
      List A → List (iteratedRadical A r n a)
  | 0, _, _, rs => rs
  | r + 1, n, a, rs =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let f : T[X] :=
        X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))
      (iteratedLocalRootCoverConstructionList A (Fin.init n) (Fin.init a) rs).map
          (AdjoinRoot.of f) ++
        [AdjoinRoot.root f]

/--
The final parameter list.  Reversing construction order puts every adjoined
root first (newest to oldest), followed by the images of the remaining
parameters.
-/
def iteratedLocalRootCoverParameterList
    (A : Type u) [CommRing A] {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (rs : List A) : List (iteratedRadical A r n a) :=
  (iteratedLocalRootCoverConstructionList A n a rs).reverse

@[simp]
theorem iteratedLocalRootCoverRoots_length
    (A : Type u) [CommRing A] {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) :
    (iteratedLocalRootCoverRoots A r n a).length = r := by
  induction r with
  | zero => simp only [iteratedLocalRootCoverRoots, List.length_nil]
  | succ r ih =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let f : T[X] :=
        X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))
      change ((iteratedLocalRootCoverRoots A r (Fin.init n) (Fin.init a)).map
        (AdjoinRoot.of f) ++ [AdjoinRoot.root f]).length = r + 1
      rw [List.length_append, List.length_map,
        ih (Fin.init n) (Fin.init a)]
      rw [List.length_singleton]

@[simp]
theorem iteratedLocalRootCoverParameterList_length
    (A : Type u) [CommRing A] {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (rs : List A) :
    (iteratedLocalRootCoverParameterList A n a rs).length =
      (List.ofFn a ++ rs).length := by
  induction r with
  | zero =>
      rw [iteratedLocalRootCoverParameterList, List.length_reverse]
      rw [iteratedLocalRootCoverConstructionList]
      rfl
  | succ r ih =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let f : T[X] :=
        X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))
      change (((iteratedLocalRootCoverConstructionList A
          (Fin.init n) (Fin.init a) rs).map (AdjoinRoot.of f) ++
        [AdjoinRoot.root f]).reverse).length = (List.ofFn a ++ rs).length
      rw [List.length_reverse, List.length_append, List.length_map]
      have hlen := ih (Fin.init n) (Fin.init a)
      rw [iteratedLocalRootCoverParameterList, List.length_reverse] at hlen
      rw [hlen]
      simp only [List.length_append, List.length_ofFn, List.length_singleton]
      omega

private theorem radicands_mem_maximalIdeal
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} {a : Fin r → A} {rs : List A}
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    ∀ i, a i ∈ maximalIdeal A := by
  intro i
  rw [← hgen]
  exact Ideal.subset_span (List.mem_append_left rs (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- A leading base parameter remains first in the construction-order list. -/
theorem iteratedLocalRootCoverConstructionList_cons
    {A : Type u} [CommRing A] {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (x : A) (rs : List A) :
    iteratedLocalRootCoverConstructionList A n a (x :: rs) =
      algebraMap A (iteratedRadical A r n a) x ::
        iteratedLocalRootCoverConstructionList A n a rs := by
  induction r with
  | zero =>
      change x :: rs = algebraMap A A x :: rs
      rw [Algebra.algebraMap_self_apply]
  | succ r ih =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let f : T[X] :=
        X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))
      change
        (iteratedLocalRootCoverConstructionList A
            (Fin.init n) (Fin.init a) (x :: rs)).map (AdjoinRoot.of f) ++
              [AdjoinRoot.root f] =
          algebraMap A (AdjoinRoot f) x ::
            (iteratedLocalRootCoverConstructionList A
              (Fin.init n) (Fin.init a) rs).map (AdjoinRoot.of f) ++
                [AdjoinRoot.root f]
      rw [ih (Fin.init n) (Fin.init a), List.map_cons]
      congr 1

/--
The construction-order list generates the maximal ideal of the final cover.
-/
private theorem ideal_ofList_iteratedLocalRootCoverConstructionList_eq_maximalIdeal
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    [IsLocalRing (iteratedRadical A r n a)]
    (hn : ∀ i, 0 < n i)
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    Ideal.ofList (iteratedLocalRootCoverConstructionList A n a rs) =
      maximalIdeal (iteratedRadical A r n a) := by
  induction r generalizing rs with
  | zero =>
      change Ideal.ofList rs = maximalIdeal A
      simpa only [List.ofFn_zero, List.nil_append] using hgen
  | succ r ih =>
      let nInit : Fin r → ℕ := Fin.init n
      let aInit : Fin r → A := Fin.init a
      let T : CommAlgCat.{u} A := iteratedRadical A r nInit aInit
      let aLastT : T := algebraMap A T (a (Fin.last r))
      let f : T[X] := X ^ n (Fin.last r) - C aLastT
      have hnInit : ∀ i, 0 < nInit i := fun i => hn i.castSucc
      have hgenInit :
          Ideal.ofList (List.ofFn aInit ++ a (Fin.last r) :: rs) =
            maximalIdeal A := by
        change Ideal.ofList
            (List.ofFn (fun i : Fin r => a i.castSucc) ++
              a (Fin.last r) :: rs) = maximalIdeal A
        rw [List.ofFn_succ'] at hgen
        simpa only [List.concat_eq_append, List.append_assoc,
          List.singleton_append] using hgen
      let : IsLocalRing T :=
        isLocalRing_iteratedRadical nInit aInit hnInit (radicands_mem_maximalIdeal hgenInit)
      have hgenT := ih (rs := a (Fin.last r) :: rs) nInit aInit hnInit hgenInit
      rw [iteratedLocalRootCoverConstructionList_cons] at hgenT
      let xs := iteratedLocalRootCoverConstructionList A nInit aInit rs
      have hstep := ideal_ofList_localRootCoverParameterList_eq_maximalIdeal
        (R := T) (a := aLastT) (rs := xs) (hn (Fin.last r)) hgenT
      have hperm := Ideal.ofList_eq_of_perm
        (List.perm_append_singleton (AdjoinRoot.root f) (xs.map (AdjoinRoot.of f)))
      exact hperm.trans hstep

/--
The images of all adjoined roots, followed by the remaining parameters,
generate the maximal ideal of the final iterated local root cover.
-/
theorem ideal_ofList_iteratedLocalRootCoverParameterList_eq_maximalIdeal
    {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    [IsLocalRing (iteratedRadical A r n a)]
    (hn : ∀ i, 0 < n i)
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    Ideal.ofList (iteratedLocalRootCoverParameterList A n a rs) =
      maximalIdeal (iteratedRadical A r n a) := by
  rw [iteratedLocalRootCoverParameterList]
  rw [Ideal.ofList_eq_of_perm
    (List.reverse_perm (iteratedLocalRootCoverConstructionList A n a rs))]
  exact ideal_ofList_iteratedLocalRootCoverConstructionList_eq_maximalIdeal
    n a rs hn hgen

/--
The final root-and-parameter list is dimension-sized.  Together with its
maximal-ideal generation theorem, this is the parameter-system statement
needed by downstream finite-cover consumers.
-/
theorem iteratedLocalRootCoverParameterList_length_eq_ringKrullDim
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : RingTheory.Sequence.IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    ringKrullDim (iteratedRadical A r n a) =
      ((iteratedLocalRootCoverParameterList A n a rs).length : WithBot ℕ∞) := by
  let B := iteratedRadical A r n a
  have : Module.Finite A B := finite_iteratedRadical n a hn
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have : Module.FaithfullyFlat A B := faithfullyFlat_iteratedRadical n a hn
  rw [iteratedLocalRootCoverParameterList_length]
  simpa only [WithBot.coe_natCast] using
    (Algebra.IsIntegral.ringKrullDim_eq A B).symm.trans
      (regularSystem_length_eq_ringKrullDim _ hreg hgen).symm

/--
A finite positive iterated Kummer root cover is regular local when the
radicands followed by the remaining parameters form a regular sequence
generating the base maximal ideal.
-/
theorem isRegularLocalRing_iteratedRadical_of_regular_parameters
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : RingTheory.Sequence.IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    IsRegularLocalRing (iteratedRadical A r n a) := by
  let B := iteratedRadical A r n a
  have ha : ∀ i, a i ∈ maximalIdeal A := radicands_mem_maximalIdeal hgen
  let : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
  let : Module.Finite A B := finite_iteratedRadical n a hn
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hparams :
      Ideal.ofList (iteratedLocalRootCoverParameterList A n a rs) =
        maximalIdeal B :=
    ideal_ofList_iteratedLocalRootCoverParameterList_eq_maximalIdeal
      n a rs hn hgen
  have hspan :
      (maximalIdeal B).spanFinrank ≤
        (iteratedLocalRootCoverParameterList A n a rs).length := by
    rw [← hparams]
    exact Stacks.RegularLocalRing.QuasiRegular.spanFinrank_ofList_le _
  refine le_trans ?_
    (iteratedLocalRootCoverParameterList_length_eq_ringKrullDim n a rs hn hreg hgen).symm.le
  exact_mod_cast hspan

/-- Normality holds for every positive iterated radical cover formed from
part of a regular system of parameters. -/
theorem isIntegrallyClosed_iteratedRadical_of_regular_parameters
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A) (rs : List A)
    (hn : ∀ i, 0 < n i)
    (hreg : RingTheory.Sequence.IsRegular A (List.ofFn a ++ rs))
    (hgen : Ideal.ofList (List.ofFn a ++ rs) = maximalIdeal A) :
    IsIntegrallyClosed (iteratedRadical A r n a) := by
  let : IsRegularLocalRing (iteratedRadical A r n a) :=
    isRegularLocalRing_iteratedRadical_of_regular_parameters n a rs hn hreg hgen
  exact _root_.isIntegrallyClosed_of_isRegularLocalRing _

end EtaleFundamentalGroups.Kummer

end
