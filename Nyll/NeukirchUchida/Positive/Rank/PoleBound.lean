/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ReciprocalLift
public import Mathlib.FieldTheory.Perfect

/-! # Two independent one-sided lifting problems -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {A B ι : Type*} [Field A] [Field B] {p : ℕ}
    {U : ι → ValuationSubring A} {W : ι → ValuationSubring B} {v : ι}
    {f : ResidueField (W v) ≃+* ResidueField (U v)}

/-- One-sided pole bounds and one prescribed Frobenius orbit
of reductions. The lifts need not be chosen compatibly. -/
def LiftsWithPoleBound (p : ℕ) (U : ι → ValuationSubring A) (W : ι → ValuationSubring B)
    (v : ι) (f : ResidueField (W v) ≃+* ResidueField (U v)) : Prop :=
  ∀ b, AperiodicResidue p (W v) b → ∃ a : A,
    (∀ u, b ∈ W u → a ∈ U u) ∧ ∃ m n, MatchesReduction p f b a m n

/-- Reversing a local matching interchanges the exponents. -/
theorem MatchesReduction.symm {V : ValuationSubring A} {T : ValuationSubring B}
    {g : ResidueField T ≃+* ResidueField V} {a : A} {b : B} {m n : ℕ}
    (h : MatchesReduction p g b a m n) : MatchesReduction p g.symm a b n m := by
  refine ⟨h.1.symm, fun ha hb ↦ ?_⟩
  apply g.injective
  rw [map_pow, g.apply_symm_apply, map_pow, h.2 hb ha]

/-- Normalize the local value of one lift without enlarging its poles. -/
theorem LiftsWithPoleBound.exact_lift [Fact p.Prime] [CharP A p] [PerfectRing A p]
    (h : LiftsWithPoleBound p U W v f) {b : B} (hb : AperiodicResidue p (W v) b) :
    ∃ a : A, (∀ u, b ∈ W u → a ∈ U u) ∧ MatchesReduction p f b a 0 0 := by
  obtain ⟨a, ha, m, n, hm⟩ := h b hb
  let d := (iterateFrobeniusEquiv A p m).symm (iterateFrobeniusEquiv A p n a)
  have hd : a ^ p ^ n = d ^ p ^ m :=
    ((iterateFrobeniusEquiv A p m).apply_symm_apply (iterateFrobeniusEquiv A p n a)).symm
  have ht := hm.shift hd
  rw [add_comm n m] at ht
  refine ⟨d, fun u hu ↦ ?_, ht.cancel⟩
  apply Horizontal.mem_of_pow_mem (n := p ^ m) (U u)
  rw [← hd]
  exact (U u).pow_mem (ha u hu) _

variable {L : Type*} [Field L] (l : Type*) [Field l] [Finite l]
    [Algebra l L] [Algebra.EssFiniteType l L] [Algebra L B] [Algebra.IsAlgebraic L B]
    [Algebra l B] [IsScalarTower l L B] [Fact p.Prime] [CharP B p] [PerfectRing B p]

/-- If the reverse lifting problem is solvable, every normalized
lift satisfying the pole bound has precisely the prescribed poles.
The composition fixes its original nonconstant residue and can
only lose poles, forcing equality by algebraic dependence. -/
theorem LiftsWithPoleBound.pole_iff
    (hW : ∀ V : ValuationSubring B, IsDivisorial l (V.comap (algebraMap L B)) →
      ∃ u, W u = V)
    (h : LiftsWithPoleBound p W U v f.symm)
    {a : A} {b : B} (hb : AperiodicResidue p (W v) b)
    (ha : ∀ u, b ∈ W u → a ∈ U u) (hf : MatchesReduction p f b a 0 0) (u : ι) :
    b ∈ W u ↔ a ∈ U u := by
  obtain ⟨c, hc, he⟩ := h.exact_lift (hf.aperiodic hb)
  have hbc : b = c := by
    apply unique_of_support (K := L) l (hf.aperiodic hb) hf.symm he
    intro V hv
    obtain ⟨w, rfl⟩ := hW V hv
    exact fun h' ↦ hc w (ha w h')
  exact ⟨ha u, fun h' ↦ hbc.symm ▸ hc u h'⟩

end Nyll.NeukirchUchida.Positive
