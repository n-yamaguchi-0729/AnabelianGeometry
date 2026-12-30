/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Dimension.KrullDimensionLeToENatTrdegRatAddOne
public import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.FinitePrimeSpectrum
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# The unique rank-one coarsening in finite transcendence degree

The dimension bound over the rationals makes the chain of overrings finite.
An automorphism preserving the given valuation therefore preserves its maximal
proper coarsening.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open scoped Pointwise

variable {A : Type*} [Field A] {U V W : ValuationSubring A}

/-- The coarsest nontrivial valuation exists in finite transcendence degree. -/
theorem exists_coarsening [CharZero A] [FinTrdeg ℚ A] (hn : U ≠ ⊤) :
    ∃ V : ValuationSubring A, IsCoatom V ∧ U ≤ V := by
  have hdim : ringKrullDim U < ⊤ := by
    apply U.ringKrullDim_le_toENat_trdeg_rat_add_one.trans_lt
    rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_top, WithBot.coe_lt_coe]
    exact ENat.add_lt_top.mpr
      ⟨Cardinal.toENat_lt_top.mpr (trdeg_lt_aleph0 ℚ A), ENat.one_lt_top⟩
  have := U.finite_primeSpectrum_of_ringKrullDim_lt_top hdim
  have : Finite (Set.Ici U) := Finite.of_injective U.primeSpectrumOrderEquiv.symm
    U.primeSpectrumOrderEquiv.symm.injective
  let B : Set.Ici U := ⟨U, Set.mem_Ici.mpr le_rfl⟩
  have hB : B ≠ ⊤ := fun e ↦ hn (congrArg Subtype.val e)
  obtain ⟨V, hv, _⟩ := (eq_top_or_exists_le_coatom B).resolve_left hB
  exact ⟨V.val, IsCoatom.of_isCoatom_coe_Ici hv, V.property⟩

/-- Any two maximal proper overrings agree. -/
theorem coarsening_unique (hv : IsCoatom V) (hw : IsCoatom W) (h : U ≤ V) (h' : U ≤ W) :
    V = W := by
  rcases le_total (⟨V, h⟩ : Set.Ici U) ⟨W, h'⟩ with he | he
  · exact (show V ≤ W from he).eq_of_not_lt (fun e ↦ hw.1 (hv.2 W e))
  · exact ((show W ≤ V from he).eq_of_not_lt (fun e ↦ hv.1 (hw.2 V e))).symm

variable {K : Type*} [Field K] [Algebra K A]

theorem smul_coatom (σ : Gal(A/K)) (hu : IsCoatom U) : IsCoatom (σ • U) := by
  let e : ValuationSubring A ≃o ValuationSubring A :=
    ⟨MulAction.toPerm σ, ValuationSubring.pointwise_smul_le_pointwise_smul_iff⟩
  exact (e.isCoatom_iff U).mpr hu

/-- The rank-one coarsening is preserved by the whole decomposition group. -/
theorem decomposition_le (hv : IsCoatom V) (h : U ≤ V) :
    U.decompositionSubgroup K ≤ V.decompositionSubgroup K := by
  intro g hg
  have hg' : g • U = U := hg
  have hh : g • U ≤ g • V := ValuationSubring.pointwise_smul_le_pointwise_smul_iff.mpr h
  rw [hg'] at hh
  exact coarsening_unique (smul_coatom g hv) hv hh h

end Nyll.NeukirchUchida.Rigid
