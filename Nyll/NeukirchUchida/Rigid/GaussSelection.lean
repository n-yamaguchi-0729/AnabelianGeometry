/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.GaussBase
public import Nyll.NeukirchUchida.Rigid.GaussDegree
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! # Choosing a relative curve adapted to a valuation of smaller residue dimension -/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal IntermediateField

universe u

private theorem algebraic_of_image_basis {k K : Type u} [Field k] [Field K] [Algebra k K]
    [CharZero K] [FinTrdeg ℚ K] {s : Set K} (hs : IsTranscendenceBasis ℚ ((↑) : s → K))
    (h : ∀ i : s, ∃ b : k, algebraMap k K b = i.val) : Algebra.IsAlgebraic k K := by
  have : CharZero k := by
    constructor
    intro a b h
    have he := congrArg (algebraMap k K) h
    rwa [map_natCast, map_natCast, Nat.cast_inj] at he
  choose b hb using h
  have hi : IsTranscendenceBasis ℚ b := by
    apply IsTranscendenceBasis.of_comp (algebraMap k K).toRatAlgHom (algebraMap k K).injective
    change IsTranscendenceBasis ℚ (fun i ↦ algebraMap k K (b i))
    simp_rw [hb]
    exact hs
  have he := hi.cardinalMk_eq_trdeg.symm.trans hs.cardinalMk_eq_trdeg
  exact trdeg_eq_zero_iff.mp (Cardinal.eq_of_add_eq_add_left
    ((trdeg_add_eq ℚ k (A := K)).trans (he.symm.trans (add_zero _).symm))
    (he.trans_lt (trdeg_lt_aleph0 ℚ K)))

variable {L : Type u} [Field L] [CharZero L] [Algebra.EssFiniteType ℚ L]
    (W : ValuationSubring L) [CharZero (ResidueField W)]

/-- At a place with at least two missing residue coordinates, one can choose
a codimension-one subfield containing lifts of a residue transcendence basis
and a function with a pole at the place. -/
theorem coefficient_field (hn : W ≠ ⊤)
    (hd : Algebra.trdeg ℚ (ResidueField W) + 1 < Algebra.trdeg ℚ L) :
    ∃ F : IntermediateField ℚ L, Algebra.EssFiniteType ℚ F ∧
      Algebra.trdeg ℚ F + 1 = Algebra.trdeg ℚ L ∧ W.comap (algebraMap F L) ≠ ⊤ ∧
      Algebra.IsAlgebraic (ResidueField (W.comap (algebraMap F L))) (ResidueField W) ∧
      ∃ t : L, Transcendental F t ∧ FiniteDimensional F⟮t⟯ L := by
  have := finTrdeg_residue W
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (ResidueField W)
  have : Finite s := finite_of_isTranscendenceBasis hs
  choose u hu using fun i : s ↦ residue_surjective i.val
  obtain ⟨hi, ht⟩ := independent_lifts W (u := u) (by simp_rw [hu]; exact hs.1)
  let M := adjoin ℚ (Set.range (fun i ↦ (u i : L)))
  have : Algebra.EssFiniteType ℚ M := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_range _))
  have hM := (independent_trdeg hi).trans hs.cardinalMk_eq_trdeg
  obtain ⟨y, hy⟩ := Set.not_subset.mp (show ¬(⊤ : ValuationSubring L) ≤ W from
    fun h ↦ hn (top_unique h))
  have hy₀ : y ≠ 0 := by rintro rfl; exact hy.2 W.zero_mem
  have hy' := Valuation.transcendental_of_ne_one M y hy₀
    (fun h ↦ hy.2 ((W.valuation_le_one_iff _).mp h.le))
  obtain ⟨F, hF, hdeg, hle, hmem, he⟩ := extend_base M hy' (by rw [← hM] at hd; exact hd)
  refine ⟨F, hF, hdeg, ?_, algebraic_of_image_basis hs ?_, he⟩
  · intro heq
    have h : (⟨y, hmem⟩ : F) ∈ W.comap (algebraMap F L) := by
      rw [heq]; exact ValuationSubring.mem_top _
    exact hy.2 h
  · intro i
    let a : F := ⟨u i, hle (subset_adjoin _ _ (Set.mem_range_self i))⟩
    let b : W.comap (algebraMap F L) := ⟨a, (u i).property⟩
    exact ⟨residue _ b, hu i⟩

end Nyll.NeukirchUchida.Rigid
