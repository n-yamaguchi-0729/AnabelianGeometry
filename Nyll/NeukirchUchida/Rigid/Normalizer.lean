/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Coarsening
public import Nyll.NeukirchUchida.Rigid.Generated
public import Nyll.NeukirchUchida.Rigid.PowerPair
public import Nyll.NeukirchUchida.Rigid.Recognition
public import Nyll.NeukirchUchida.Rigid.Torsion
public import Nyll.NeukirchUchida.Rigid.Uniqueness

/-!
# Recognizing a rank-one decomposition group containing a normalizer

A noncommuting pair as above fixes a valuation. In finite transcendence
degree its unique rank-one coarsening is characterized already by the
second generator, so the full normalizer preserves it. This applies to any
continuous image in which the second generator survives.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    {σ τ : Gal(A/K)}

/-- A single nontrivial pro-2 element of a rank-one decomposition group
forces its whole procyclic normalizer into that decomposition group. -/
theorem normalizes_decomposition {U : ValuationSubring A} (hu : IsCoatom U)
    (ht : IsPElement 2 τ) (hn : τ ≠ 1) (h : τ ∈ U.decompositionSubgroup K) {g : Gal(A/K)}
    (hg : g * τ * g⁻¹ ∈ (Subgroup.zpowers τ).topologicalClosure) :
    g ∈ U.decompositionSubgroup K := by
  have he : g * τ * g⁻¹ ∈ U.decompositionSubgroup K :=
    (Subgroup.zpowers τ).topologicalClosure_minimal (Subgroup.zpowers_le.mpr h)
      (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed
        K U) hg
  have hd : τ ∈ (g⁻¹ • U).decompositionSubgroup K := by
    change τ • (g⁻¹ • U) = g⁻¹ • U
    have hh : g • (τ • (g⁻¹ • U)) = U :=
      (mul_smul g τ (g⁻¹ • U)).symm.trans ((mul_smul (g * τ) g⁻¹ U).symm.trans he)
    rw [← inv_smul_smul g (τ • (g⁻¹ • U)), hh]
  apply (U.decompositionSubgroup K).inv_mem_iff.mp
  exact coatom_unique ht hn (smul_coatom g⁻¹ hu) hu hd h

variable [FinTrdeg ℚ K]

/-- Under a nontrivial power relation there is a unique rank-one valuation
whose decomposition group contains the second generator. -/
theorem PowerPair.rankOne (h : PowerPair σ τ) (hs : Fixes σ 4) (ht : Fixes τ 4)
    (hn : τ ≠ 1) : ∃! U : ValuationSubring A, IsCoatom U ∧ τ ∈ U.decompositionSubgroup K := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : FinTrdeg ℚ A := FinTrdeg.trans ℚ K A
  obtain ⟨a, m, he, ha⟩ := h.nontrivial
  obtain ⟨H, hc, s, t, rfl, rfl, hp⟩ :=
    exists_pair h.left h.right h.power (not_commute he ha h.right ht hn)
  obtain ⟨W, hw, hw'⟩ := hp.containment hc hs ht
  have hw₀ : W ≠ ⊤ := by
    intro e
    apply hw
    rw [e]
    exact top_unique (fun _ _ ↦ ValuationSubring.mem_top _)
  obtain ⟨U, hu, hle⟩ := exists_coarsening hw₀
  have hU := decomposition_le hu hle (hw' t.property)
  exact ⟨U, ⟨hu, hU⟩, fun V hv ↦ coatom_unique h.right hn hv.1 hu hv.2 hU⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {s t : G}

/-- Images of normalizers in absolute Galois groups are contained in rank-one
decomposition groups as soon as the inertia generator survives. -/
theorem PowerPair.image (h : PowerPair s t) (f : G →ₜ* Gal(A/K))
    (hs : Fixes (f s) 4) (ht : Fixes (f t) 4) (hn : f t ≠ 1) :
    ∃ U : ValuationSubring A, IsCoatom U ∧ ∀ g : G,
      g * t * g⁻¹ ∈ (Subgroup.zpowers t).topologicalClosure → f g ∈ U.decompositionSubgroup K := by
  obtain ⟨U, ⟨hu, hh⟩, -⟩ := (h.map f).rankOne hs ht hn
  exact ⟨U, hu, fun g hg ↦ normalizes_decomposition hu (h.map f).right hn hh
    (map_conjugate f hg)⟩

end Nyll.NeukirchUchida.Rigid
