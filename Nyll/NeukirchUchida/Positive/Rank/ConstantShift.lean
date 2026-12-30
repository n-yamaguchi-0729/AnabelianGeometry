/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.AlignedReduction
public import Nyll.NeukirchUchida.Positive.AperiodicResidue
public import Nyll.NeukirchUchida.Horizontal.GenericFamily

/-! # Translating functions with nonconstant reduction -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing
open Horizontal (GenericFamily)

variable {A B k ι J : Type*} [Field A] [Field B] [Field k] [Finite k]
    [Algebra k A] [Algebra.IsAlgebraic k A] {p : ℕ} {x : B} {V : ValuationSubring B}

include k in
/-- A function nonconstant in a single residue field differs from
every element of every embedded algebraic constant field. -/
theorem AperiodicResidue.sub_embedding_ne_zero (hx : AperiodicResidue p V x)
    (b : A →+* B) (c : A) : x - b c ≠ 0 := by
  intro h
  obtain ⟨hx, hy⟩ := hx
  have he : reduceConstants k b V c = residue V ⟨x, hx⟩ :=
    congrArg (residue V) (Subtype.ext (sub_eq_zero.mp h).symm)
  have hc : Aperiodic p c := by
    intro i j hij
    apply hy
    rw [← he]
    exact (map_pow _ _ _).symm.trans
      ((congrArg (reduceConstants k b V) hij).trans (map_pow _ _ _))
  exact hc.transcendental k (Algebra.IsAlgebraic.isAlgebraic c)

variable {l : Filter ι} {W : J → ι → ValuationSubring B}

include k in
/-- Simultaneous regularity of all constant translates on all
members of a finite collection of generic families. No finiteness
assumption on the set of constants is required. -/
theorem eventually_integral_translates [Finite J]
    (hw : ∀ j, GenericFamily l (W j)) (b : A →+* B) (x : B) :
    ∀ᶠ i in l, ∀ j, x ∈ W j i ∧ ∀ c, x - b c ∈ W j i := by
  apply eventually_all.mpr
  intro j
  exact (hw j x).mono fun i hi ↦ ⟨hi, fun c ↦
    (W j i).sub_mem hi (constant_embedding_mem k b (W j i) c)⟩

end Nyll.NeukirchUchida.Positive
