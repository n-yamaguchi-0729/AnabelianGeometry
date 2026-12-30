/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.PrimeTransport

/-! # Transport of inertia with finite residue into a global function field -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (l : Type*) [Field l] [Finite l] [Algebra l L] [Algebra (RatFunc l) L]
    [IsScalarTower l (RatFunc l) L] [FunctionField l L]
    {U : ValuationSubring A} [Finite (ResidueField (U.comap (algebraMap K A)))]
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP K p] [CharP L p]

include l in
/-- Every nontrivial primary element of inertia over a finite residue
field has image in the same inertia group on the curve. No rank bound
on the source valuation is assumed. -/
theorem finite_residue_transport (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ) (hne : ℓ ≠ p)
    (t : U.decompositionSubgroup K) (hi : t ∈ U.inertiaSubgroup K)
    (ht : IsPElement ℓ t.val) (hn : t.val ≠ 1) :
    ∃ W : ValuationSubring B, W ≠ ⊤ ∧ ∀ s ∈ U.inertiaSubgroup K,
      IsPElement ℓ s.val → s.val ≠ 1 → ∃ w ∈ W.inertiaSubgroup L, w.val = φ s.val := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  obtain ⟨σ, q, h⟩ := exists_pair_of_finite_residue hne t hi ht hn
  obtain ⟨W, u, hu, he⟩ := h.transport φ ho hne
  have h' : PowerPair ℓ (φ σ.val) u.val q := he.symm ▸ h.map φ
  have hw := curve_coatom (K := L) l (proper_of_inertia hu h'.ne_one)
  refine ⟨W, hw.1, fun s hs hp h₀ ↦ ?_⟩
  have hd : φ s.val ∈ W.decompositionSubgroup L := by
    rw [h'.decomposition_iff ho hne hw hu, he]
    exact (decomposition_limit hne s t hi ht hn (h.fixes ho)).map φ
  obtain ⟨τ, r, hr⟩ := exists_pair_of_finite_residue hne s hs hp h₀
  obtain ⟨V, v, hv, hv'⟩ := hr.transport φ ho hne
  have hr' : PowerPair ℓ (φ τ.val) v.val r := hv'.symm ▸ hr.map φ
  have hVW := unique_of_tower hne hr'.primary hr'.ne_one (hr'.fixes ho)
    (curve_coatom (K := L) l (proper_of_inertia hv hr'.ne_one)) hw v.property
    (show v.val ∈ W.decompositionSubgroup L by rw [hv']; exact hd)
  subst V
  exact ⟨v, hv, hv'⟩

end Nyll.NeukirchUchida.Positive
