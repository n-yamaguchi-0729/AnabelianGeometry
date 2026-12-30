/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.Divisorial
public import Nyll.NeukirchUchida.Positive.Rank.RankDescent

/-! # Intrinsic dimension tests for divisors through algebraic towers -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open Horizontal (ValueIndependent)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    {U : ValuationSubring A} {d : ℕ}

local notation "V" => U.comap (algebraMap K A)

/-- A proper valuation lies over a divisor exactly when it admits
a full refinement and its own rational rank is at most one. -/
theorem divisorial_iff_rank (hd : Algebra.trdeg k K = d) :
    IsDivisorial k V ↔ U ≠ ⊤ ∧ (∃ S ≤ U, ValueRankAtLeast K d S) ∧
      ∀ r, ValueRankAtLeast K r U → r ≤ 1 := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := h.dimension
    have hd' : d = e + 1 := Nat.cast_inj.mp (hd.symm.trans he)
    rw [hd']
    refine ⟨h.coatom.1, h.refinement he, ?_⟩
    obtain ⟨b⟩ := h.basis he
    rintro r ⟨x, hx⟩
    exact basis_dimension hx b
  rintro ⟨hn, ⟨S, hs, x, hx⟩, hr⟩
  have hv : (V) ≠ ⊤ := mt U.eq_top_of_comap_eq_top hn
  obtain ⟨r, e, j, he, ⟨c⟩, hf, ht⟩ := coarsening_dimensions k hs hx hd
  obtain ⟨y, hy⟩ := basis_values c
  have hle := hr r ⟨y, (hy 2).independent (by decide)⟩
  have hpos := c.positive hv
  refine ⟨hv, j, hf, ?_⟩
  rw [ht, hd, show d = e + 1 by omega, Nat.cast_succ]

/-- Rational rank may be computed on the entire algebraic closure
or on the original field. -/
theorem rank_on_closure (K : Type*) [Field K] [Algebra K A] [Algebra.IsAlgebraic K A] :
    ValueRankAtLeast K d U ↔ ∃ x : Fin d → Aˣ, ValueIndependent U x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, independent_comap hx⟩
  rintro ⟨x, hx⟩
  exact Horizontal.ValueIndependent.descend K hx

variable {D : Type*} [Field D] [Algebra K D] [Algebra D A] [IsScalarTower K D A]
    [Algebra k D] [IsScalarTower k K D] [FiniteDimensional K D]

/-- Being a divisor is independent of the finite level at which
one tests a fixed prolongation. Purely inseparable levels are allowed. -/
theorem divisorial_iff_level :
    IsDivisorial k V ↔ IsDivisorial k (U.comap (algebraMap D A)) := by
  have : Algebra.IsAlgebraic D A := Algebra.IsAlgebraic.tower_top (K := K) D
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  rw [divisorial_iff_rank k hn, divisorial_iff_rank k (trdeg_finite_level (D := D) k hn)]
  simp only [rank_on_closure]

end Nyll.NeukirchUchida.Positive
