/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Minimal
import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.IndependentLifts
import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.SumFinrankResidueFieldLeFinrank
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! # Degree bounds at a horizontal place -/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal Module

variable {E : Type*} [Field E] (V : ValuationSubring E)

/-- The residue degree at a single extension of a valuation is bounded
by the field degree. -/
theorem residue_finrank (F : Type*) [Field F] [Algebra F E] [FiniteDimensional F E] :
    FiniteDimensional (ResidueField (V.comap (algebraMap F E))) (ResidueField V) ∧
    finrank (ResidueField (V.comap (algebraMap F E))) (ResidueField V) ≤ finrank F E := by
  obtain ⟨h, h'⟩ :=
    ValuationSubring.sum_finrank_residueField_le_finrank_of_forall_mem_iff
      (V.comap (algebraMap F E)) (fun _ : Unit ↦ V) (Function.injective_of_subsingleton _)
      (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
  exact ⟨h (), by simpa only [Fintype.sum_unique] using h'⟩

variable [CharZero E] [CharZero (ResidueField V)]

/-- Lifting independent residues produces independent elements whose generated
subfield is trivially valued. -/
theorem independent_lifts {ι : Type*} {u : ι → V}
    (h : AlgebraicIndependent ℚ (fun i ↦ residue V (u i))) :
    AlgebraicIndependent ℚ (fun i ↦ (u i : E)) ∧
      V.valuation.IsTrivialOn (IntermediateField.adjoin ℚ (Set.range (fun i ↦ (u i : E)))) := by
  have := isTrivialOn_rat V
  exact ValuationSubring.independent_residue_lifts ℚ V.subtype.toRatAlgHom
    (fun _ ↦ rfl) (residue V).toRatAlgHom (fun _ ↦ rfl) h

/-- A nontrivial valuation trivial on the rationals strictly lowers finite
transcendence degree on reduction. -/
theorem trdeg_residue_lt [FinTrdeg ℚ E] (hn : V ≠ ⊤) :
    Algebra.trdeg ℚ (ResidueField V) < Algebra.trdeg ℚ E := by
  have := isTrivialOn_rat V
  exact ValuationSubring.trdeg_residue_lt_of_compatible ℚ V.subtype.toRatAlgHom
    (fun _ ↦ rfl) (residue V).toRatAlgHom (fun _ ↦ rfl) hn

end Nyll.NeukirchUchida.Rigid
