/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.IndependentLifts
public import Nyll.NeukirchUchida.Positive.Rank.ResidualValues

/-! # Lifting independent residue coordinates over finite fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField
open Horizontal (ValueIndependent)

variable {K : Type*} [Field K] (k : Type*) [Field k] [Algebra k K]
    {V : ValuationSubring K} {e r : ℕ}

private theorem independent_length {x : Fin e → K} (h : AlgebraicIndependent k x) :
    e ≤ Algebra.trdeg k K := by
  rw [← Cardinal.lift_le.{0}]
  simpa only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
    using h.lift_cardinalMk_le_trdeg

variable [Finite k] {R : ValuationSubring (ResidueField V)}
    {y : Fin e → (ResidueField V)ˣ} {x : Fin r → Kˣ}

include k in
private theorem lift_residual_values (hy : ValueIndependent R y) :
    ∃ F : IntermediateField k K, Algebra.EssFiniteType k F ∧
      e ≤ Algebra.trdeg k F ∧ V.valuation.IsTrivialOn F := by
  have := trivial_on_finite k V
  let i := (algebraMap k K).codRestrict V fun a ↦ (V.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ a)
  let _ : Algebra k V := i.toAlgebra
  let _ : Algebra k (ResidueField V) := ((residue V).comp i).toAlgebra
  let f : V →ₐ[k] K := { toRingHom := V.subtype, commutes' _ := rfl }
  let s : V →ₐ[k] ResidueField V := { toRingHom := residue V, commutes' _ := rfl }
  have := trivial_on_finite k R
  choose u hu using fun j ↦ residue_surjective (y j : ResidueField V)
  have hs : AlgebraicIndependent k (s ∘ u) := by
    change AlgebraicIndependent k (fun j ↦ residue V (u j))
    simp only [hu]
    exact hy.algebraicIndependent k
  obtain ⟨hi, hv⟩ := ValuationSubring.independent_residue_lifts k f (fun _ ↦ rfl) s
    (fun _ ↦ rfl) hs
  let F := adjoin k (Set.range (f ∘ u))
  let a (j : Fin e) : F := ⟨f (u j), subset_adjoin _ _ (Set.mem_range_self j)⟩
  have ha : AlgebraicIndependent k a := AlgebraicIndependent.of_comp F.val hi
  exact ⟨F, essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range _)),
    independent_length k ha, hv⟩

/-- A value family and a residue value family of complementary
dimensions yield a relative presentation over a trivially valued
subfield of precisely the residue dimension. -/
theorem complementary_coordinates (hx : ValueIndependent V x) (hy : ValueIndependent R y)
    [Algebra.EssFiniteType k K] (hd : Algebra.trdeg k K = ↑(r + e)) :
    ∃ F : IntermediateField k K, Algebra.EssFiniteType k F ∧ Algebra.trdeg k F = e ∧
      V.valuation.IsTrivialOn F ∧ Algebra.trdeg F K = r := by
  obtain ⟨F, hf, hl, hv⟩ := lift_residual_values k hy
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  have hr := independent_length F (hx.algebraicIndependent F)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k F)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 F K)
  have he := (trdeg_add_eq (A := K) k F).trans hd
  rw [hm, hn, ← Nat.cast_add, Nat.cast_inj] at he
  have lem : e ≤ m := Nat.cast_le.mp (hl.trans_eq hm)
  have lrn : r ≤ n := Nat.cast_le.mp (hr.trans_eq hn)
  exact ⟨F, hf, hm.trans (congrArg Nat.cast (show m = e by omega)), hv,
    hn.trans (congrArg Nat.cast (show n = r by omega))⟩

end Nyll.NeukirchUchida.Positive
