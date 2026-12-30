/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.IntegralValuesAt
public import Nyll.NeukirchUchida.Positive.Rank.ResidualValues
public import Nyll.NeukirchUchida.Positive.Rank.Coarsening

/-! # Inertia of a coarsening as an intersection over its full refinements -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open Horizontal (ValueIndependent ValueBasis)

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U S : ValuationSubring A} {d : ℕ}
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]

local notation "V" => U.comap (algebraMap K A)
local notation "T" => S.comap (algebraMap K A)

private theorem independent_residue_upstairs {r : ℕ}
    (hs : S ≤ U) (b : ValueBasis T d) (c : ValueBasis V r) :
    ∃ e : ℕ, r + e = d ∧ ∃ R : ValuationSubring (ResidueField U),
      ∃ y : Fin e → (ResidueField U)ˣ, ValueIndependent R y := by
  have h : (T) ≤ (V) := fun _ hx ↦ hs hx
  obtain ⟨e, he, y, hy⟩ := residual_rank h b c
  let f := ResidueField.map (U.comapHom (algebraMap K A))
  let _ : Algebra (ResidueField V) (ResidueField U) := f.toAlgebra
  obtain ⟨R, hR⟩ := Horizontal.prolong (A := ResidueField U)
    ((T).residueValuationSubring V h)
  rw [← hR] at hy
  exact ⟨e, he, R, _, independent_comap hy⟩

include K in
omit [Algebra.EssFiniteType k K] in
private theorem coefficient_map (U : ValuationSubring A) :
    Nonempty (k →+* ResidueField U) := by
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have := trivial_on_finite k U
  let f := (algebraMap k A).codRestrict U fun x ↦
    (U.valuation_le_one_iff _).mp (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ x)
  exact ⟨(residue U).comp f⟩

variable [IsAlgClosure K A]

/-- If a valuation has a full-rank refinement, any two of its
integral elements are integral at some such refinement. -/
theorem integral_refinement (hr : ValueRankAtLeast K d S) (hd : Algebra.trdeg k K = d)
    (hs : S ≤ U) {a b : A} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ P : ValuationSubring A, P ≤ U ∧ ValueRankAtLeast K d P ∧ a ∈ P ∧ b ∈ P := by
  obtain ⟨x, hx⟩ := hr
  obtain ⟨c⟩ := full_value_basis k hx hd.le
  obtain ⟨r, ⟨w⟩⟩ := coarsening_basis_at_level k hs hx hd K
  obtain ⟨e, he, R, y, hy⟩ := independent_residue_upstairs hs c w
  obtain ⟨j⟩ := coefficient_map (K := K) k U
  let _ : Algebra k (ResidueField U) := j.toAlgebra
  obtain ⟨Q, h₁, h₂, z, hz⟩ := integral_values k hy
    (residue U ⟨a, ha⟩) (residue U ⟨b, hb⟩)
  obtain ⟨P, hP, hp, _⟩ := Horizontal.exists_refinement U Q
  refine ⟨P, hP, ?_, (hp ⟨a, ha⟩).mpr h₁, (hp ⟨b, hb⟩).mpr h₂⟩
  obtain ⟨u, hu⟩ := basis_values w
  have hi := independent_comap ((hu 2).independent (by decide))
  obtain ⟨v, hv⟩ := independent_refinement hP hp hi hz
  rw [← he]
  exact Horizontal.ValueIndependent.descend K hv

/-- Every coarsening's inertia is the intersection of the full
inertia groups of all its full-rank refinements. This includes
the wild subgroups and does not require a discrete coarsening. -/
theorem inertia_iff_refinements (hr : ValueRankAtLeast K d S) (hd : Algebra.trdeg k K = d)
    (hs : S ≤ U) (g : Gal(A/K)) :
    g ∈ U.inertiaSubgroupIn K ↔
      ∀ P ≤ U, ValueRankAtLeast K d P → g ∈ P.inertiaSubgroupIn K := by
  refine ⟨fun hg _ h _ ↦ inertia_refinement h hg, fun h ↦ ?_⟩
  apply mem_inertia_iff_difference.mpr
  intro a ha
  rw [← U.mem_nonunits_iff, U.mem_nonunits_iff_or]
  by_cases hzero : g a - a = 0
  · exact Or.inl hzero
  right
  intro hb
  obtain ⟨P, hP, hp, h₁, h₂⟩ := integral_refinement k hr hd hs ha hb
  have hm := mem_inertia_iff_difference.mp (h _ hP hp) a h₁
  exact ((P.mem_nonunits_iff_or).mp ((P.mem_nonunits_iff).mpr hm)).elim hzero
    (fun hn ↦ hn h₂)

end Nyll.NeukirchUchida.Positive
