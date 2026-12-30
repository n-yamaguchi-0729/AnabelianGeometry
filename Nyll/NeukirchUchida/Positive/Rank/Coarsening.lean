/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FullCorrespondence
public import Nyll.NeukirchUchida.Rigid.Coarsening
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.IntegralDomain

/-! # Rank-one coarsenings in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {U S : ValuationSubring A}

/-- A refinement enlarges the inertia subgroup, as the maximal
ideal of the coarser ring is contained in that of the finer ring. -/
theorem inertia_refinement (h : S ≤ U) : U.inertiaSubgroupIn K ≤ S.inertiaSubgroupIn K := by
  intro g hg
  obtain ⟨t, ht, rfl⟩ := (U.mem_inertiaSubgroupIn_iff K).mp hg
  apply (S.mem_inertiaSubgroupIn_iff K).mpr
  apply inertia_of_difference
  intro x hx
  exact S.mem_nonunits_iff.mp (ValuationSubring.nonunits_le_nonunits.mpr h
    ((mem_inertiaGroup_iff_sub_mem_nonunits U t).mp ht ⟨x, h hx⟩))

variable (k : Type*) [Field k] [Finite k]

include k in
private theorem finite_overrings [Algebra k A] [FinTrdeg k A] (V : ValuationSubring A) :
    Finite (Set.Ici V) := by
  have hdim : ringKrullDim V < ⊤ := by
    apply (V.ringKrullDim_le_ringKrullDim_comap_add_trdeg (K := k)).trans_lt
    rw [ringKrullDim_eq_zero_of_isField
      (Finite.isField_of_domain (V.comap (algebraMap k A))), zero_add,
      ← WithBot.coe_top, WithBot.coe_lt_coe]
    exact Cardinal.toENat_lt_top.mpr (trdeg_lt_aleph0 k A)
  have := V.finite_primeSpectrum_of_ringKrullDim_lt_top hdim
  exact Finite.of_injective V.primeSpectrumOrderEquiv.symm
    V.primeSpectrumOrderEquiv.symm.injective

include K k in
/-- Every nontrivial valuation of the algebraic closure has a
rank-one coarsening over a finitely generated field. -/
theorem rank_one_coarsening [Algebra k K] [Algebra.EssFiniteType k K] [IsAlgClosure K A]
    (hu : U ≠ ⊤) : ∃ V : ValuationSubring A, IsCoatom V ∧ U ≤ V := by
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FinTrdeg k A := FinTrdeg.trans k K A
  have := finite_overrings k U
  let B : Set.Ici U := ⟨U, Set.mem_Ici.mpr le_rfl⟩
  have hB : B ≠ ⊤ := fun e ↦ hu (congrArg Subtype.val e)
  obtain ⟨V, hv, _⟩ := (eq_top_or_exists_le_coatom B).resolve_left hB
  exact ⟨V.val, IsCoatom.of_isCoatom_coe_Ici hv, V.property⟩

end Nyll.NeukirchUchida.Positive
