/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SmoothBaseChange
public import Nyll.EtaleFundamentalGroups.Kummer.IteratedRadical.Basic
public import Mathlib.RingTheory.Ideal.Height
import StacksFrontier.RingTheory.Etale.Height
import StacksFrontier.RingTheory.QuasiFinite.Dimension

/-!
# The selected one-root cover inside a full radical cover

The full height-two radical cover contains the selected one-root cover by
base change along the preceding iterated radical extension.  This file makes
that map canonical, proves that it is finite faithfully flat, and identifies
the contraction of the selected height-one root prime.  The contraction is
the input needed to compare the fixed generic tensor component over the
simple selected-root DVR with the same component over the full cover.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u

/-- The full cover is finite over its selected one-root subcover. -/
theorem fullRootCoverSelectedRoot_moduleFinite
    {R : Type u} [CommRing R]
    {d : ℕ} (n : Fin d → ℕ) (a : Fin d → R)
    (hn : ∀ k, 0 < n k) (N : ℕ) (y : R) :
    let B := iteratedRadical R d n a
    let g : R[X] := X ^ N - C y
    let S := AdjoinRoot g
    let F : B[X] := X ^ N - C (algebraMap R B y)
    let D := AdjoinRoot F
    let : Algebra S D := rootBaseChangeRootAlgebra R B N y
    Module.Finite S D := by
  intro B g S F D sharedOwner1
  let : Module.Finite R B := finite_iteratedRadical n a hn
  let T := S ⊗[R] B
  let : Algebra S T := Algebra.TensorProduct.leftAlgebra
  let : Module.Finite S T := Module.Finite.base_change R S B
  let e : T ≃ₐ[S] D := rootBaseChangeOverRootAlgEquiv R B N y
  exact Module.Finite.equiv e.toLinearEquiv

/-- The full cover is faithfully flat over its selected one-root subcover. -/
theorem fullRootCoverSelectedRoot_faithfullyFlat
    {R : Type u} [CommRing R] [Nontrivial R]
    {d : ℕ} (n : Fin d → ℕ) (a : Fin d → R)
    (hn : ∀ k, 0 < n k) (N : ℕ) (y : R) :
    let B := iteratedRadical R d n a
    let g : R[X] := X ^ N - C y
    let S := AdjoinRoot g
    let F : B[X] := X ^ N - C (algebraMap R B y)
    let D := AdjoinRoot F
    let : Algebra S D := rootBaseChangeRootAlgebra R B N y
    Module.FaithfullyFlat S D := by
  intro B g S F D sharedOwner1
  let : Module.FaithfullyFlat R B :=
    faithfullyFlat_iteratedRadical n a hn
  let T := S ⊗[R] B
  let : Algebra S T := Algebra.TensorProduct.leftAlgebra
  let : Module.FaithfullyFlat S T := inferInstance
  let e : T ≃ₐ[S] D := rootBaseChangeOverRootAlgEquiv R B N y
  exact Module.FaithfullyFlat.of_linearEquiv S T e.symm.toLinearEquiv

/-- A selected height-one root prime of the full cover contracts to the
selected root prime of the simple one-root cover. -/
theorem fullRootCoverSelectedRoot_under_eq_span_root
    {R : Type u} [CommRing R] [IsDomain R]
    {d : ℕ} (n : Fin d → ℕ) (a : Fin d → R)
    (hn : ∀ k, 0 < n k) (N : ℕ) (y : R) :
    let B := iteratedRadical R d n a
    let g : R[X] := X ^ N - C y
    let S := AdjoinRoot g
    let F : B[X] := X ^ N - C (algebraMap R B y)
    let D := AdjoinRoot F
    let : Algebra S D := rootBaseChangeRootAlgebra R B N y
    ∀ [IsDomain S]
      (_hroot : Prime (AdjoinRoot.root g))
      (q : Ideal D) [q.IsPrime], q.height = 1 →
      q = Ideal.span ({AdjoinRoot.root F} : Set D) →
      q.under S = Ideal.span ({AdjoinRoot.root g} : Set S) := by
  dsimp only
  intro _ hroot q _ hqHeight hq
  let B := iteratedRadical R d n a
  let g : R[X] := X ^ N - C y
  let S := AdjoinRoot g
  let F : B[X] := X ^ N - C (algebraMap R B y)
  let D := AdjoinRoot F
  let : Algebra S D := rootBaseChangeRootAlgebra R B N y
  let : Module.Finite S D :=
    fullRootCoverSelectedRoot_moduleFinite n a hn N y
  let : Module.FaithfullyFlat S D :=
    fullRootCoverSelectedRoot_faithfullyFlat n a hn N y
  have hUnderHeight : (q.under S).height = 1 :=
    (le_antisymm (Ideal.height_le_height_of_liesOver_of_hasGoingDown (q.under S) q)
      (Ideal.height_le_height_of_liesOver_of_quasiFiniteAt (q.under S) q)).trans hqHeight
  have hrootMem : AdjoinRoot.root g ∈ q.under S := by
    change algebraMap S D (AdjoinRoot.root g) ∈ q
    rw [rootBaseChangeRootAlgebra_root R B N y]
    rw [hq]
    exact Ideal.mem_span_singleton_self _
  exact (q.under S).eq_span_singleton_of_height_eq_one
    hUnderHeight hrootMem hroot

end EtaleFundamentalGroups.Kummer

end
