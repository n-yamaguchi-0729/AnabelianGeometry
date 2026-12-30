/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.Divisorial
public import Nyll.NeukirchUchida.Positive.Rank.IntegralValues
public import Nyll.NeukirchUchida.Horizontal.Refinement
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.InvariantValuation
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.BaseAction

/-! # Full-rank flags invariant under a periodic automorphism -/

public section

universe u v

open IsLocalRing
open Nyll.NeukirchUchida.Horizontal (ValueIndependent)
open scoped Pointwise

namespace Nyll.NeukirchUchida.Positive

private theorem invariant_values {k E : Type u} [Field k] [Finite k] [Field E]
    [Algebra k E] [Algebra.EssFiniteType k E] (g : Gal(E/k))
    {n d : ℕ} (hn : 0 < n) (hg : g ^ n = 1) (hd : Algebra.trdeg k E = d)
    (s : Set E) (hs : s.Finite) :
    ∃ V : ValuationSubring E, s ⊆ V ∧ (∀ x, g x ∈ V ↔ x ∈ V) ∧
      ∃ z : Fin d → Eˣ, ValueIndependent V z := by
  induction d generalizing E with
  | zero =>
    exact ⟨⊤, fun _ _ ↦ ValuationSubring.mem_top _, fun _ ↦
      iff_of_true (ValuationSubring.mem_top _) (ValuationSubring.mem_top _),
      Fin.elim0, fun _ _ j ↦ j.elim0⟩
  | succ d ih =>
    obtain ⟨V, hv, hsV, hfix, i, ht, hfg, he⟩ :=
      AlgebraicCurve.exists_invariant_divisorial_valuation g hn hg hd s hs
    have hdiv : IsDivisorial k V :=
      ⟨hv, inferInstance, hfg, by rw [he, hd, Nat.cast_succ]⟩
    obtain ⟨U, hu⟩ := Horizontal.prolong (A := E) V
    have hb := (show IsDivisorial k (U.comap (algebraMap E E)) by rwa [hu]).basis hd
    rw [hu] at hb
    obtain ⟨b⟩ := hb
    obtain ⟨x, hx⟩ := basis_values b
    have hmem : g ∈ V.decompositionSubgroup k := by
      apply (V.decompositionSubgroup k).inv_mem_iff.mp
      change g⁻¹ • V = V
      exact SetLike.ext fun y ↦ ValuationSubring.mem_inv_pointwise_smul_iff.trans (hfix y)
    let σ : V.decompositionSubgroup k := ⟨g, hmem⟩
    let f := V.residueActionOverBase k
    have hp : f σ ^ n = 1 := by
      rw [← map_pow, show σ ^ n = 1 from Subtype.ext hg, map_one]
    let S := residue V '' (V.subtype ⁻¹' s)
    have hS : S.Finite := (hs.preimage (show Function.Injective V.subtype from
      Subtype.val_injective).injOn).image _
    obtain ⟨W, hsW, hσ, y, hy⟩ := ih (f σ) hp he S hS
    obtain ⟨T, hle, hT, -⟩ := Horizontal.exists_refinement V W
    refine ⟨T, fun a ha ↦ ?_, fun a ↦ ?_, ?_⟩
    · let t : V := ⟨a, hsV ha⟩
      exact (hT t).mpr (hsW ⟨t, ha, rfl⟩)
    · by_cases ha : a ∈ V
      · let t : V := ⟨a, ha⟩
        exact (hT (σ • t)).trans ((hσ (residue V t)).trans (hT t).symm)
      exact iff_of_false (fun h ↦ ha ((hfix a).mp (hle h))) (fun h ↦ ha (hle h))
    · rw [Nat.add_comm]
      exact independent_refinement hle hT ((hx 2).independent (by decide)) hy

/-- A finite-order automorphism of a finitely generated extension of a finite
field fixes a full-rank valuation. The valuation may be required to be integral
on any specified finite subset, independently of the automorphism. -/
theorem exists_invariant_full_rank {k : Type u} {E : Type v} [Field k] [Finite k] [Field E]
    [Algebra k E] [Algebra.EssFiniteType k E] (g : Gal(E/k))
    {n d : ℕ} (hn : 0 < n) (hg : g ^ n = 1) (hd : Algebra.trdeg k E = d)
    (s : Set E) (hs : s.Finite) :
    ∃ V : ValuationSubring E, s ⊆ V ∧ (∀ x, g x ∈ V ↔ x ∈ V) ∧
      ∃ z : Fin d → Eˣ, ValueIndependent V z := by
  let F := (⊥ : IntermediateField k E)
  have : Finite F := Finite.of_injective (IntermediateField.botEquiv k E)
    (IntermediateField.botEquiv k E).injective
  have : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp k F E
  have hd' : Algebra.trdeg F E = d := by
    rw [← trdeg_add_eq k F, trdeg_eq_zero (R := k) (A := F), zero_add] at hd
    exact hd
  let σ : Gal(E/F) := AlgEquiv.ofCommutes g.toRingEquiv fun a ↦ by
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp a.property
    exact (congrArg g hx.symm).trans ((g.commutes x).trans hx)
  have hp : σ ^ n = 1 := by
    apply AlgEquiv.restrictScalarsHom_injective k
    rw [map_pow, map_one]
    exact hg
  exact invariant_values σ hn hp hd' s hs

end Nyll.NeukirchUchida.Positive
