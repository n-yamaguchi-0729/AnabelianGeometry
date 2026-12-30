/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.Choose
import StacksFrontier.RingTheory.Valuation.TranscendentalResidueRatio

/-!
# Residue fields of finite valued extensions

A relation over the field can be tested over the valuation ring. A common
divisor of the finitely many coefficients normalizes one coordinate to a
unit. This also works when the residue data live in several fields.
-/

@[expose] public section

/-- A family is independent if every integral relation vanishes coordinatewise
modulo the maximal ideal. -/
theorem ValuationSubring.linearIndependent_of_residue_relations
    {E M ι : Type*} [Field E] [AddCommGroup M] [Module E M]
    (O : ValuationSubring E) (y : ι → M)
    (test : ∀ (s : Finset ι) (q : s → O),
      (∑ i : s, (q i : E) • y i) = 0 → ∀ i, IsLocalRing.residue O (q i) = 0) :
    LinearIndependent E y := by
  classical
  let : Module O M := Module.compHom M O.subtype
  have : IsScalarTower O E M := ⟨fun a b m ↦ mul_smul (a : E) b m⟩
  apply (LinearIndependent.iff_fractionRing O E).mp
  apply linearIndependent_iff'.mpr
  intro s g hg i hi
  by_contra hn
  obtain ⟨j, hj, hd⟩ := ValuationRing.exists_dvd_forall_of_finset s ⟨i, hi⟩ g
  have hj0 : g j ≠ 0 := fun h ↦ hn (zero_dvd_iff.mp (h ▸ hd i hi))
  choose q hq using fun l : s ↦ hd l l.property
  have hj1 : q ⟨j, hj⟩ = 1 :=
    mul_left_cancel₀ hj0 ((hq ⟨j, hj⟩).symm.trans (mul_one _).symm)
  have rel : (∑ l : s, (q l : E) • y l) = 0 := by
    have hjE : (g j : E) ≠ 0 := fun h ↦ hj0 (Subtype.ext h)
    refine (smul_eq_zero.mp (show (g j : E) • (∑ l : s, (q l : E) • y l) = 0 from
      ?_)).resolve_left hjE
    rw [Finset.smul_sum]
    change (∑ l ∈ s, (g l : E) • y l) = 0 at hg
    rw [← Finset.sum_coe_sort s (fun l ↦ (g l : E) • y l)] at hg
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) hg
    rw [← mul_smul, hq l]
    rfl
  have hz := test s q rel ⟨j, hj⟩
  rw [hj1, map_one] at hz
  exact one_ne_zero hz

noncomputable section
namespace Valuation
open IsLocalRing
variable {K L Γ Δ : Type*} [Field K] [Field L] [Algebra K L]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
variable (v : Valuation K Γ) (w : Valuation L Δ) [v.HasExtension w]

/-- Linearly independent residues have linearly independent representatives. -/
theorem linearIndependent_lifts_residue {ι : Type*}
    (b : ι → w.valuationSubring)
    (hb : LinearIndependent (ResidueField v.valuationSubring)
      (fun i => residue w.valuationSubring (b i))) :
    LinearIndependent K (fun i => (b i : L)) := by
  apply v.valuationSubring.linearIndependent_of_residue_relations
  intro s c hc
  have hsum : ∑ i : s, algebraMap v.valuationSubring w.valuationSubring (c i) * b i = 0 := by
    apply w.valuationSubring.subtype_injective
    rw [map_sum, map_zero]
    simp only [Algebra.smul_def] at hc
    exact hc
  have hres : ∑ i : s, residue v.valuationSubring (c i) •
      residue w.valuationSubring (b i) = 0 := by
    have h := congrArg (residue w.valuationSubring) hsum
    simp only [map_sum, map_mul, map_zero] at h
    simpa only [Algebra.smul_def,
      HasExtension.algebraMap_residue_eq_residue_algebraMap] using h
  have hbind : LinearIndependent (ResidueField v.valuationSubring)
      (fun i : s => residue w.valuationSubring (b i)) :=
    hb.comp (fun i : s => (i : ι)) Subtype.val_injective
  exact Fintype.linearIndependent_iff.mp hbind (fun i ↦ residue v.valuationSubring (c i)) hres

/-- A finite valued extension has finite residue degree. -/
theorem finiteDimensional_residueField [FiniteDimensional K L] :
    FiniteDimensional (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) := by
  classical
  let b := Module.Basis.ofVectorSpace (ResidueField v.valuationSubring)
    (ResidueField w.valuationSubring)
  choose t ht using fun i => (residue_surjective (R := w.valuationSubring)) (b i)
  have hind : LinearIndependent (ResidueField v.valuationSubring)
      (fun i => residue w.valuationSubring (t i)) := by
    simpa only [ht] using b.linearIndependent
  have : Finite (Module.Basis.ofVectorSpaceIndex (ResidueField v.valuationSubring)
      (ResidueField w.valuationSubring)) := (linearIndependent_lifts_residue v w t hind).finite
  exact b.finiteDimensional_of_finite
end Valuation
