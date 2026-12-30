/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.KummerAlgebra
import StacksFrontier.RingTheory.Nagata.PthRoot

/-!
# Regularity of a local Kummer root cover

For `B = R[X] / (X ^ n - a)`, replacing the first parameter of a regular
system by its root gives a generating list for the maximal ideal of `B`.
The extension is integral and faithfully flat, so Stacks 00OK identifies
the dimensions of `R` and `B`. Hence the list has the required length.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open IsLocalRing

universe u

noncomputable section

/-- The parameter list on the root cover: the new root replaces `a`. -/
def localRootCoverParameterList
    (R : Type u) [CommRing R] (n : ℕ) (a : R) (rs : List R) :
    List (AdjoinRoot (X ^ n - C a)) :=
  AdjoinRoot.root (X ^ n - C a) ::
    rs.map (AdjoinRoot.of (X ^ n - C a))

@[simp]
theorem localRootCoverParameterList_length
    (R : Type u) [CommRing R] (n : ℕ) (a : R) (rs : List R) :
    (localRootCoverParameterList R n a rs).length = (a :: rs).length := by
  simp only [localRootCoverParameterList, List.length_cons, List.length_map]

/--
If `a :: rs` generates the maximal ideal of `R`, then the root followed by
the images of `rs` generates the maximal ideal of the local root cover.
-/
theorem ideal_ofList_localRootCoverParameterList_eq_maximalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ} (hn : 0 < n)
    {a : R} {rs : List R}
    (hgen : Ideal.ofList (a :: rs) = maximalIdeal R) :
    letI : IsLocalRing (AdjoinRoot (X ^ n - C a)) :=
      isLocalRing_adjoinRoot_X_pow_sub_C hn (by
        rw [← hgen, Ideal.ofList_cons]
        exact (show Ideal.span {a} ≤ Ideal.span {a} ⊔ Ideal.ofList rs from le_sup_left)
          (Ideal.mem_span_singleton_self a))
    Ideal.ofList (localRootCoverParameterList R n a rs) =
      maximalIdeal (AdjoinRoot (X ^ n - C a)) := by
  let f : R[X] := X ^ n - C a
  let B := AdjoinRoot f
  have ha : a ∈ maximalIdeal R := by
    rw [← hgen, Ideal.ofList_cons]
    exact (show Ideal.span {a} ≤ Ideal.span {a} ⊔ Ideal.ofList rs from le_sup_left)
      (Ideal.mem_span_singleton_self a)
  let : IsLocalRing B := isLocalRing_adjoinRoot_X_pow_sub_C hn ha
  rw [maximalIdeal_adjoinRoot_X_pow_sub_C hn ha]
  apply le_antisymm
  · rw [localRootCoverParameterList, Ideal.ofList_cons]
    apply sup_le
    · exact le_sup_right
    · refine le_trans ?_ le_sup_left
      rw [← Ideal.map_ofList]
      apply Ideal.map_mono
      rw [← hgen, Ideal.ofList_cons]
      exact le_sup_right
  · apply sup_le
    · rw [← hgen, Ideal.map_ofList, List.map_cons, Ideal.ofList_cons]
      apply sup_le
      · rw [Ideal.span_le]
        rintro x (rfl : x = AdjoinRoot.of f a)
        rw [show AdjoinRoot.of f a = AdjoinRoot.root f ^ n from
          (Stacks.Nagata.PthRootDescent.root_pow_eq (p := n) a).symm]
        exact Ideal.pow_mem_of_mem _ (by
          rw [localRootCoverParameterList, Ideal.ofList_cons]
          exact (show Ideal.span {AdjoinRoot.root (X ^ n - C a)} ≤
              Ideal.span {AdjoinRoot.root (X ^ n - C a)} ⊔
                Ideal.ofList (rs.map (AdjoinRoot.of (X ^ n - C a))) from le_sup_left)
            (Ideal.mem_span_singleton_self _)) n hn
      · rw [localRootCoverParameterList, Ideal.ofList_cons]
        exact le_sup_right
    · rw [localRootCoverParameterList, Ideal.ofList_cons]
      exact le_sup_left

/--
The replacement family on the root cover is a dimension-sized generating
family of its maximal ideal.  In particular, the adjoined root is the new
first regular parameter in the embedding-dimension sense.
-/
theorem localRootCoverParameterList_length_eq_ringKrullDim
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} (hn : 0 < n) {a : R} {rs : List R}
    (hreg : RingTheory.Sequence.IsRegular R (a :: rs))
    (hgen : Ideal.ofList (a :: rs) = maximalIdeal R) :
    ringKrullDim (AdjoinRoot (X ^ n - C a)) =
      ((localRootCoverParameterList R n a rs).length : WithBot ℕ∞) := by
  let B := AdjoinRoot (X ^ n - C a)
  have : Module.Finite R B :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite R _ a n ⟨hn.ne'⟩
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have : Module.FaithfullyFlat R B := faithfullyFlat_adjoinRoot_X_pow_sub_C hn a
  rw [localRootCoverParameterList_length]
  simpa only [WithBot.coe_natCast] using
    (Algebra.IsIntegral.ringKrullDim_eq R B).symm.trans
      (regularSystem_length_eq_ringKrullDim _ hreg hgen).symm

/--
The positive local Kummer root cover is regular local when `a` occurs first in
a regular sequence generating the base maximal ideal.

All hypotheses are supplied by an explicit strict-normal-crossings parameter
chart: no regularity or dimension statement about the target is assumed.
-/
theorem isRegularLocalRing_adjoinRoot_X_pow_sub_C_of_regular_parameters
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} (hn : 0 < n) {a : R} {rs : List R}
    (hreg : RingTheory.Sequence.IsRegular R (a :: rs))
    (hgen : Ideal.ofList (a :: rs) = maximalIdeal R) :
    IsRegularLocalRing (AdjoinRoot (X ^ n - C a)) := by
  let : IsRegularLocalRing R := isRegularLocalRing_of_regularSystem _ hreg hgen
  let : NeZero n := ⟨hn.ne'⟩
  have ha : Prime a := prime_of_mem_regularSystem hreg hgen List.mem_cons_self
  exact AlgebraicGeometry.Abhyankar.isRegularLocalRing R n
    ((mem_maximalIdeal a).mpr ha.not_isUnit) ha.ne_zero
    (quotient_geometry_of_mem_regularSystem hreg hgen List.mem_cons_self).2

end

end EtaleFundamentalGroups.Kummer
