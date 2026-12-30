/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ResidueGenerators
public import Nyll.NeukirchUchida.Positive.AperiodicResidue

/-! # Interpolation restricted to nonconstant reductions -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {A B ι : Type*} [Field A] [Field B] {V : ValuationSubring B}
    {p : ℕ} [Fact p.Prime] [CharP B p]

/-- Regularity and residue agreement on functions whose reduction
at the auxiliary place is nonconstant force regularity on the
whole valuation ring. -/
theorem integral_of_aperiodic (hv : ∃ x, AperiodicResidue p V x)
    (U : ValuationSubring A) (W : ValuationSubring B)
    (i : B →+* A) (r : ResidueField W →+* ResidueField U)
    (h : ∀ b : B, AperiodicResidue p V b → ∀ hb : b ∈ W, ∃ ha : i b ∈ U,
      r (residue W ⟨b, hb⟩) = residue U ⟨i b, ha⟩) :
    W ≤ U.comap i := by
  apply integral_of_intersection U W V i r
  intro b hV hb
  by_cases hn : AperiodicResidue p V b
  · exact h b hn hb
  obtain ⟨x, hx, hx'⟩ := exists_aperiodic_integral hv W
  obtain ⟨ha, he⟩ := h x hx hx'
  obtain ⟨hc, hf⟩ := h (x + b) (hx.add_of_not hV hn) (W.add_mem _ _ hx' hb)
  have h' : i b ∈ U := by
    have hs := U.sub_mem hc ha
    rwa [map_add, add_sub_cancel_left] at hs
  refine ⟨h', ?_⟩
  have hsum : (⟨i (x + b), hc⟩ : U) = ⟨i x, ha⟩ + ⟨i b, h'⟩ := Subtype.ext (map_add i x b)
  change r (residue W ((⟨x, hx'⟩ : W) + ⟨b, hb⟩)) = _ at hf
  rw [map_add, map_add, he, hsum, map_add] at hf
  exact add_left_cancel hf

/-- Interpolate only the functions with nonconstant reduction at
one auxiliary place. Their lifts are chosen independently, with no
constraints involving sums or products. -/
theorem embedding_of_aperiodic_residues (hv : ∃ x, AperiodicResidue p V x)
    (U : ι → ValuationSubring A) (W : ι → ValuationSubring B)
    (ha : ∀ s : Set A, s.Finite → ∃ i, s ⊆ U i)
    (hb : ∀ s : Set B, s.Finite → ∃ i, s ⊆ W i)
    (r : ∀ i, ResidueField (W i) →+* ResidueField (U i))
    (h : ∀ b : B, AperiodicResidue p V b → ∃ a : A,
      (∀ i, b ∈ W i ↔ a ∈ U i) ∧ ∀ i, ∀ hx : b ∈ W i, ∀ hy : a ∈ U i,
        r i (residue (W i) ⟨b, hx⟩) = residue (U i) ⟨a, hy⟩) :
    ∃ j : B →+* A, ∀ i, W i ≤ (U i).comap j := by
  let s := {x | AperiodicResidue p V x}
  let x : s → B := Subtype.val
  choose y hy he using fun b : s ↦ h b b.property
  have hgen : Subfield.closure (Set.range x) = ⊤ := by
    have hs : Set.range x = s := by
      apply Set.ext
      intro b
      exact ⟨by rintro ⟨c, rfl⟩; exact c.property, fun h ↦ ⟨⟨b, h⟩, rfl⟩⟩
    rw [hs]
    exact closure_aperiodic hv
  obtain ⟨j, hj⟩ := embedding_of_residue_generators U W ha hb
    (fun i ↦ (r i).comp (residue (W i))) (fun i ↦ residue (U i)) x y hgen
    (fun i c ↦ hy c i) (fun i c ↦ he c i)
  refine ⟨j, fun i ↦ integral_of_aperiodic hv (U i) (W i) j (r i) ?_⟩
  intro b hV hW
  let c : s := ⟨b, hV⟩
  have h' : j b = y c := hj c
  rw [h']
  exact ⟨(hy c i).mp hW, he c i hW _⟩

end Nyll.NeukirchUchida.Positive
