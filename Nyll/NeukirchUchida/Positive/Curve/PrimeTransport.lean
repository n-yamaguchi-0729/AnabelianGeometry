/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.PowerCriterion
public import Nyll.NeukirchUchida.Positive.Curve.Element

/-! # Transport of decomposition groups by a primary inertia element -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP K p] [CharP L p]
    {U : ValuationSubring A} {W : ValuationSubring B}

include k l in
/-- For a primary inertia element, the transported decomposition group
specifies a unique target place of the algebraic closure. -/
theorem transport_primary (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ) (hne : ℓ ≠ p)
    (t : U.decompositionSubgroup K) (hi : t ∈ U.inertiaSubgroup K)
    (ht : IsPElement ℓ t.val) (hn : t.val ≠ 1) :
    ∃! W : ValuationSubring B, W ≠ ⊤ ∧
      ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  obtain ⟨σ, q, h⟩ := (inertia_iff_pair k ho hne t.val).mp ⟨⟨U, t, hi, rfl⟩, hn, ht⟩
  obtain ⟨W, s, hs, he⟩ := h.transport φ ho hne
  have h' : PowerPair ℓ (φ σ) s.val q := he.symm ▸ h.map φ
  have hu := curve_coatom (K := K) k (proper_of_inertia hi hn)
  have hw := curve_coatom (K := L) l (proper_of_inertia hs h'.ne_one)
  refine ⟨W, ⟨hw.1, fun g ↦ ?_⟩, ?_⟩
  · rw [h.decomposition_iff ho hne hu hi, h'.decomposition_iff ho hne hw hs, he]
    exact ⟨fun a ↦ a.map φ, fun a ↦ by
      simpa only [ContinuousMulEquiv.symm_apply_apply] using a.map φ.symm⟩
  rintro V ⟨hv, hd⟩
  exact unique_of_tower hne h'.primary h'.ne_one (h'.fixes ho)
    (curve_coatom (K := L) l hv) hw (he.symm ▸ (hd _).mp t.property) s.property

include k l in
/-- Once decomposition groups are matched, all primary inertia elements
at that place are matched for the same isomorphism. -/
theorem inertia_of_transport (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ) (hne : ℓ ≠ p)
    (hw : W ≠ ⊤)
    (hd : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (t : U.decompositionSubgroup K) (hi : t ∈ U.inertiaSubgroup K)
    (ht : IsPElement ℓ t.val) (hn : t.val ≠ 1) :
    ∃ s ∈ W.inertiaSubgroup L, s.val = φ t.val := by
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  obtain ⟨σ, q, h⟩ := (inertia_iff_pair k ho hne t.val).mp ⟨⟨U, t, hi, rfl⟩, hn, ht⟩
  obtain ⟨V, s, hs, he⟩ := h.transport φ ho hne
  have h' : PowerPair ℓ (φ σ) s.val q := he.symm ▸ h.map φ
  have e : V = W := unique_of_tower hne h'.primary h'.ne_one (h'.fixes ho)
    (curve_coatom (K := L) l (proper_of_inertia hs h'.ne_one)) (curve_coatom (K := L) l hw)
    s.property (he.symm ▸ (hd _).mp t.property)
  exact e ▸ (show ∃ s ∈ V.inertiaSubgroup L, s.val = φ t.val from ⟨s, hs, he⟩)

end Nyll.NeukirchUchida.Positive
