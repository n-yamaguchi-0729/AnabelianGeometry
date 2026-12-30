/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.PrimeResidueDegree
public import Nyll.NeukirchUchida.Rigid.GaussPoles
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteCoordinate

/-! # Relative coefficient fields adapted to a pole -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Horizontal
open IsLocalRing IntermediateField AlgebraicCurve

universe u

variable {L : Type u} [Field L] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) L]
    [Algebra.EssFiniteType (ZMod p) L]

/-- A single relative curve handles the entire family of divisors
where a fixed function has a pole. In residue codimension greater
than one, use the pole as part of the coefficient field. In residue
codimension one, use it as the curve parameter. Only finitely many
divisors of the latter kind can be trivial on the coefficients. -/
theorem pole_coefficient_field (W : ValuationSubring L) {x : L} (hx : x ∉ W) :
    ∃ F : IntermediateField (ZMod p) L, Algebra.EssFiniteType (ZMod p) F ∧
      Algebra.trdeg (ZMod p) F + 1 = Algebra.trdeg (ZMod p) L ∧
      Algebra.IsAlgebraic (ResidueField (W.comap (algebraMap F L))) (ResidueField W) ∧
      {T : ValuationSubring L | x ∉ T ∧ T.comap (algebraMap F L) = ⊤}.Finite ∧
      ∃ t : L, Transcendental F t ∧ FiniteDimensional F⟮t⟯ L := by
  have hn : W ≠ ⊤ := fun h ↦ hx (h.symm ▸ ValuationSubring.mem_top x)
  obtain ⟨M, _, hM, _, ht, hv, ha⟩ := residue_coefficient_field p W hn
  have hx₀ : x ≠ 0 := fun h ↦ hx (h.symm ▸ W.zero_mem)
  have hx' := Valuation.transcendental_of_ne_one M x hx₀
    (fun h ↦ hx ((W.valuation_le_one_iff _).mp h.le))
  have hl : Algebra.trdeg (ZMod p) M + 1 ≤ Algebra.trdeg (ZMod p) L := by
    obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 (ZMod p) L)
    rw [hd] at ht ⊢
    cases d with
    | zero => rw [Nat.cast_zero] at ht; exact (not_lt_zero ht).elim
    | succ d =>
      rw [Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at ht
      rw [Nat.cast_succ]
      exact add_le_add_left ht _
  rcases hl.lt_or_eq with h | h
  · obtain ⟨F, hf, he, hm, hy, ht⟩ := Rigid.extend_base M hx' h
    refine ⟨F, hf, he, ha F hm, Set.finite_empty.subset ?_, ht⟩
    rintro T ⟨hxT, hT⟩
    exact (hxT (show (⟨x, hy⟩ : F) ∈ T.comap (algebraMap F L) by
      rw [hT]; exact ValuationSubring.mem_top _)).elim
  have htr : Algebra.trdeg M L = 1 := by
    exact Cardinal.eq_of_add_eq_add_left ((trdeg_add_eq (ZMod p) M (A := L)).trans h.symm)
      (trdeg_lt_aleph0 (ZMod p) M)
  have : Algebra.EssFiniteType M L := Algebra.EssFiniteType.of_comp (ZMod p) M L
  have hf := finiteDimensional_adjoin_of_trdeg_eq_one htr hx'
  exact ⟨M, hM, h, ha M le_rfl, Rigid.finite_poles x, x, hx', hf⟩

end Nyll.NeukirchUchida.Positive
