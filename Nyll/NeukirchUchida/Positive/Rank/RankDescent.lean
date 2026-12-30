/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RankChange
public import Nyll.NeukirchUchida.Positive.Rank.StableLevels

/-! # Rational rank under restriction to an algebraic subfield -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal (ValueIndependent)

variable {L B : Type*} [Field L] [Field B] [Algebra L B]
    {d : ℕ} {W : ValuationSubring B}

/-- The rational value ranks over the original field and an
arbitrary intermediate algebraic extension coincide. -/
theorem rank_restrict_tower (C : Type*) [Field C] [Algebra L C] [Algebra C B]
    [IsScalarTower L C B] [Algebra.IsAlgebraic L C] :
    (∃ x : Fin d → Lˣ, ValueIndependent (W.comap (algebraMap L B)) x) ↔
      ∃ y : Fin d → Cˣ, ValueIndependent (W.comap (algebraMap C B)) y := by
  rw [IsScalarTower.algebraMap_eq L C B, ← ValuationSubring.comap_comap]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, independent_comap hx⟩
  rintro ⟨y, hy⟩
  exact Horizontal.ValueIndependent.descend L hy

end Nyll.NeukirchUchida.Positive
