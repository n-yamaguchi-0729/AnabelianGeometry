/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Refinement
public import Nyll.NeukirchUchida.Horizontal.ResidueAction
public import Mathlib.FieldTheory.FinTrdeg
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Minimal invariant valuations and their residue action -/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing Horizontal ValuationSubring
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {g : Gal(A/K)}
    {V : ValuationSubring A}

private theorem mem_iff (hg : g ∈ V.decompositionSubgroup K) (x : A) : g x ∈ V ↔ x ∈ V := by
  have he : g⁻¹ • V = V := (V.decompositionSubgroup K).inv_mem hg
  change g • x ∈ V ↔ x ∈ V
  rw [← mem_inv_pointwise_smul_iff, he]

/-- Intersections of chains give a finest invariant valuation extending
any given invariant valuation. -/
theorem exists_minimal (D : Subgroup Gal(A/K)) (V : ValuationSubring A)
    (hd : D ≤ V.decompositionSubgroup K) :
    ∃ U ≤ V, Minimal (fun T : ValuationSubring A ↦ D ≤ T.decompositionSubgroup K) U := by
  refine zorn_ge_nonempty₀ {T : ValuationSubring A | D ≤ T.decompositionSubgroup K}
    (fun c hc he _ _ ↦ ?_) V hd
  let S := ⨅ W : c, W.val.toSubring
  have hs (x : A) : x ∈ S ↔ ∀ W : c, x ∈ W.val := Subring.mem_iInf
  have hv (x : A) : x ∈ S ∨ x⁻¹ ∈ S := by
    rw [hs, hs]
    by_cases h : ∀ W : c, x ∈ W.val
    · exact Or.inl h
    push Not at h
    obtain ⟨W, hw⟩ := h
    refine Or.inr fun T ↦ ?_
    rcases he.total W.property T.property with h | h
    · exact (T.val.mem_or_inv_mem x).resolve_left (fun hx ↦ hw (h hx))
    · exact h ((W.val.mem_or_inv_mem x).resolve_left hw)
  let U := ValuationSubring.ofSubring S hv
  refine ⟨U, ?_, fun W hw x hx ↦ (hs x).mp hx ⟨W, hw⟩⟩
  intro g hg
  rw [← Subgroup.inv_mem_iff, decompositionSubgroup, MulAction.mem_stabilizer_iff]
  ext x
  rw [mem_inv_pointwise_smul_iff]
  exact (hs (g x)).trans ((forall_congr' fun W ↦ mem_iff
    (show g ∈ W.val.decompositionSubgroup K from hc W.property hg) x).trans (hs x).symm)

/-- No nontrivial valuation of the residue field is fixed by the group
when the original valuation was already chosen minimal. -/
theorem residue_eq_top {D : Subgroup Gal(A/K)}
    (hm : Minimal (fun T : ValuationSubring A ↦ D ≤ T.decompositionSubgroup K) V)
    (W : ValuationSubring (ResidueField V))
    (hw : ∀ g ∈ D, ∀ hg : g ∈ V.decompositionSubgroup K,
      residueAction K V ⟨g, hg⟩ ∈
        W.decompositionSubgroup (ResidueField (V.comap (algebraMap K A)))) :
    W = ⊤ := by
  obtain ⟨U, hu, he, -⟩ := exists_refinement V W
  have hU : D ≤ U.decompositionSubgroup K := by
    intro g hg
    rw [← Subgroup.inv_mem_iff, decompositionSubgroup, MulAction.mem_stabilizer_iff]
    ext x
    rw [mem_inv_pointwise_smul_iff]
    by_cases hx : x ∈ V
    · let a : V := ⟨x, hx⟩
      let s : V.decompositionSubgroup K := ⟨g, hm.1 hg⟩
      exact (he (s • a)).trans ((mem_iff (hw g hg s.property) (residue V a)).trans (he a).symm)
    · exact iff_of_false (fun h ↦ hx ((mem_iff (hm.1 hg) x).mp (hu h))) (fun h ↦ hx (hu h))
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := residue_surjective x
  exact (he a).mp (hm.2 hU hu a.property)

/-- In characteristic zero a residue field still has finite transcendence
degree over the rationals. -/
theorem finTrdeg_residue [CharZero A] [FinTrdeg ℚ A] (V : ValuationSubring A)
    [CharZero (ResidueField V)] : FinTrdeg ℚ (ResidueField V) := by
  have := isTrivialOn_rat V
  let f : V →ₐ[ℚ] A := { toRingHom := V.subtype, commutes' := fun _ ↦ rfl }
  let r := (residue V).toRatAlgHom
  exact FinTrdeg.of_trdeg ((trdeg_le_of_surjective r residue_surjective).trans_lt
    ((trdeg_le_of_injective f Subtype.val_injective).trans_lt (trdeg_lt_aleph0 ℚ A)))

end Nyll.NeukirchUchida.Rigid
