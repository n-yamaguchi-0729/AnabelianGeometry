/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.JointValuation
public import Nyll.NeukirchUchida.Positive.Tame.Converse
public import Nyll.NeukirchUchida.Positive.Curve.Witness

/-! # Transport of a full inertia group to the radicals of a single valuation -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {p q ℓ : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact ℓ.Prime] [CharP K p] [CharP L q]
    {U : ValuationSubring A} [Finite (ResidueField (U.comap (algebraMap K A)))]

/-- Transport the unit-radical test simultaneously for every inertia
element at a valuation with finite residue field. The target valuation
is obtained before choosing any family of independent elements. -/
theorem transport_inertia_units (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ)
    (hp : ℓ ≠ p) (hq : ℓ ≠ q) (hf : ∀ g : Gal(B/L), Fixes g ℓ) :
    ∃ W : ValuationSubring L, ∀ x ∈ W.unitGroup, ∀ u : B,
      u ^ ℓ = algebraMap L B x → ∀ t ∈ U.inertiaSubgroup K, φ t.val u = u := by
  have : CharP B q := charP_of_injective_ringHom (algebraMap L B).injective q
  let H := (inertiaGroupInAut K U).comap φ.symm.toMulEquiv.toMonoidHom
  have hc : IsClosed (H : Set Gal(B/L)) :=
    (inertiaGroupInAut_isClosed K U).preimage φ.symm.continuous_toFun
  have hr (g : Gal(B/L)) (hg : g ∈ H) (ht : IsPElement ℓ g) (hn : g ≠ 1) :
      ∃ σ n, PowerPair ℓ σ g n := by
    change φ.symm g ∈ inertiaGroupInAut K U at hg
    obtain ⟨t, hi, he⟩ := hg
    change t.val = φ.symm g at he
    have ht' : IsPElement ℓ t.val := he.symm ▸ ht.map φ.symm
    have hn' : t.val ≠ 1 := by
      rw [he]
      exact (map_ne_one_iff φ.symm φ.symm.injective).mpr hn
    obtain ⟨s, n, h⟩ := exists_pair_of_finite_residue hp t hi ht' hn'
    refine ⟨φ s.val, n, ?_⟩
    simpa only [he, φ.apply_symm_apply] using h.map φ
  obtain ⟨W, hw⟩ := common_valuation ho hq H hc (fun g _ ↦ hf g) hr
  refine ⟨W, fun x hx u hu t ht ↦ hw x hx u hu _ ?_⟩
  change φ.symm (φ t.val) ∈ inertiaGroupInAut K U
  rw [φ.symm_apply_apply]
  exact ⟨t, ht, rfl⟩

end Nyll.NeukirchUchida.Positive
