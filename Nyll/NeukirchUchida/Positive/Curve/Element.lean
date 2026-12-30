/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Converse
public import Nyll.NeukirchUchida.Positive.Tame.Recognition
public import Nyll.NeukirchUchida.Positive.Curve.Places

/-! # A group test for primary inertia elements over a global function field -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A]

/-- An element supported by inertia somewhere over the base field. -/
def InertiaElement (K : Type*) [Field K] [Algebra K A] (τ : Gal(A/K)) : Prop :=
  ∃ (U : ValuationSubring A) (t : U.decompositionSubgroup K),
    t ∈ U.inertiaSubgroup K ∧ t.val = τ

/-- Nontrivial inertia automatically gives a proper valuation. -/
theorem proper_of_inertia {U : ValuationSubring A} {t : U.decompositionSubgroup K}
    (ht : t ∈ U.inertiaSubgroup K) (hn : t.val ≠ 1) : U ≠ ⊤ := by
  intro h
  apply hn
  apply AlgEquiv.ext
  intro x
  have hx (a : A) : a ∈ U := by rw [h]; exact ValuationSubring.mem_top _
  have he : t.val x - x ∈ U.nonunits :=
    (mem_inertiaGroup_iff_sub_mem_nonunits U t).mp ht ⟨x, hx x⟩
  rw [U.mem_nonunits_iff_or] at he
  exact sub_eq_zero.mp (he.resolve_right (not_not.mpr (hx _)))

variable (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [FunctionField k K] [IsAlgClosure K A]
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [CharP K p]

include k in
/-- Exactly the nonidentity pro-ℓ inertia elements admit a normalized
expanding conjugator, for any odd prime different from the characteristic. -/
theorem inertia_iff_pair (ho : Odd ℓ) (hne : ℓ ≠ p) (τ : Gal(A/K)) :
    InertiaElement K τ ∧ τ ≠ 1 ∧ IsPElement ℓ τ ↔
      ∃ (σ : Gal(A/K)) (q : ℕ), PowerPair ℓ σ τ q := by
  constructor
  · rintro ⟨⟨U, t, ht, rfl⟩, hn, ha⟩
    have hv : U.comap (algebraMap K A) ≠ ⊤ :=
      fun e ↦ proper_of_inertia ht hn (U.eq_top_of_comap_eq_top e)
    have := finite_curve_residue k _ hv
    obtain ⟨s, q, hs⟩ := exists_pair_of_finite_residue hne t ht ha hn
    exact ⟨s.val, q, hs⟩
  rintro ⟨σ, q, h⟩
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  exact ⟨h.inertia ho hne, h.ne_one, h.primary⟩

end Nyll.NeukirchUchida.Positive
