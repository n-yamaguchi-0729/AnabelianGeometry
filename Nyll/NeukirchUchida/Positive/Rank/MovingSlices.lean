/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.CoordinateSlices
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.BasisShear
public import Mathlib.Order.Filter.Curry

/-! # Simultaneous slices of unbounded polynomial degree -/

public section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing IntermediateField AlgebraicCurve
open Horizontal (GenericFamily)

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) A]
    {t : K} {x : Fin (d + 1) → K}

local notation "C" => algebraicClosure (ZMod p) A
local notation "I" => ℕ × C

/-- At exponent `n`, the first coordinate reduces to the `n`-th
power of the second plus an arbitrary algebraic constant. The
remaining coordinates are independent for every specialization,
and any fixed function is eventually integral. -/
theorem moving_slices (hd : Algebra.trdeg (ZMod p) K = ↑(d + 2 : ℕ))
    (h : IsTranscendenceBasis (ZMod p) (Fin.cons t x : Fin (d + 2) → K)) :
    ∃ U : I → ValuationSubring A, GenericFamily ((atTop : Filter ℕ).curry cofinite) U ∧
      ∀ i : I, U i ≠ ⊤ ∧ IndependentAt p (U i) (algebraMap K A ∘ x) ∧
        algebraMap K A (t - x 0 ^ i.1) - (i.2 : A) ∈ (U i).nonunits := by
  have hs (n : ℕ) :
      IsTranscendenceBasis C (Fin.cons (algebraMap K A (t - x 0 ^ n)) (algebraMap K A ∘ x) :
        Fin (d + 2) → A) := by
    have hb := lifted_basis (A := A) hd (basis_sub_pow h n)
    rw [Fin.comp_cons] at hb
    exact hb
  choose U hu hv using fun n ↦ basis_slices (p := p) (hs n)
  refine ⟨Function.uncurry U, fun a ↦ ?_, fun i ↦ hv i.1 i.2⟩
  exact eventually_curry_iff.mpr (Eventually.of_forall fun n ↦ hu n a)

end Nyll.NeukirchUchida.Positive
