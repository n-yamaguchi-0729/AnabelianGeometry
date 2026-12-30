/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Rational

/-!
# The polynomial form of Belyi's theorem

The postcomposition can be taken over the rationals even when the initial
polynomial is defined over an arbitrary algebraic extension of the rationals.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- A rational polynomial sends a prescribed finite set of algebraic numbers
and all of its finite critical points to zero or one. -/
theorem exists_polynomial (s : Set K) (hs : s.Finite) :
    ∃ p : ℚ[X], MapsWithCriticalValues (p.map (algebraMap ℚ K)) s {0, 1} := by
  obtain ⟨q, hq⟩ := rationalize K s hs
  let p := q.map (algebraMap ℚ K)
  let t := (fun x => p.eval x) '' (s ∪ {x | p.derivative.eval x = 0})
  have ht : t.Finite := by
    unfold t
    rw [Set.image_union]
    exact (hs.image _).union (finite_criticalValues hq.1)
  have hf := ht.preimage (algebraMap ℚ K).injective.injOn
  obtain ⟨r, hr⟩ := reduceRational K hf.toFinset
  refine ⟨r.comp q, ?_⟩
  rw [map_comp]
  refine hr.comp ⟨hq.1, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := hq.2 x hx
  exact ⟨a, hf.mem_toFinset.mpr (show algebraMap ℚ K a ∈ t from ⟨x, hx, ha.symm⟩), ha⟩

/-- Every nonconstant polynomial over an algebraic extension of ℚ becomes
a Belyi polynomial after postcomposition with a rational polynomial. -/
theorem exists_postcomposition {f : K[X]} (hf : f.natDegree ≠ 0) :
    ∃ q : ℚ[X], IsBelyiPolynomial ((q.map (algebraMap ℚ K)).comp f) := by
  obtain ⟨q, hq⟩ := exists_polynomial _ (finite_criticalValues hf)
  exact ⟨q, hq.comp ⟨hf, fun x hx => ⟨x, hx.resolve_left (Set.notMem_empty x), rfl⟩⟩⟩

end Nyll.ModuliOfCurves.Belyi
