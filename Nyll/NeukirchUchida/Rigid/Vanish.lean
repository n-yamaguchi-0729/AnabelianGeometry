/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Primary
public import Nyll.ValuedFieldTheory.Ramification.ClosedSubgroups
public import Mathlib.Topology.Instances.ZMod

/-! # Detecting prime order characters on pro-p elements of inertia -/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic RamificationTheory.HilbertRamification.ValuationSubring

/-- On a closed subgroup of a compact group, a character of order dividing
`p` is determined by its values on elements of pro-p order. -/
theorem vanish_of_primary {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {p : ℕ} [Fact p.Prime] (H : Subgroup G) (hc : IsClosed (H : Set G))
    (ψ : H → ZMod p) (hψ : Continuous ψ) (ha : ∀ g t, ψ (g * t) = ψ g + ψ t)
    (hv : ∀ g : H, IsPElement p g.val → ψ g = 0) (g : H) : ψ g = 0 := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨t, ht, he⟩ := exists_primary (Fact.out : p.Prime) g
  have hz : ψ t = 0 := hv t fun U ↦ ht (U.comap H.subtype continuous_subtypeVal)
  have hpow (n : ℕ) : ψ (g ^ n) = n * ψ g := by
    induction n with
    | zero =>
      have h := ha 1 1
      rw [one_mul, left_eq_add] at h
      rw [pow_zero, h, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, ha, ih, Nat.cast_succ, add_mul, one_mul]
  by_contra hn
  have hh : IsClosed {z : H | ψ z ≠ 0} :=
    (isClosed_discrete ({0}ᶜ : Set (ZMod p))).preimage hψ
  refine (show ψ t ≠ 0 from closure_minimal ?_ hh he) hz
  rintro _ ⟨n, hi, rfl⟩
  change ψ (g ^ n) ≠ 0
  rw [hpow]
  exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff n p).mp hi) hn

/-- A quadratic character on an open subgroup vanishes on inertia if it
vanishes there on elements of pro-2 order. -/
theorem vanish_of_inertia {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (U : ValuationSubring A) (D : OpenSubgroup Gal(A/K))
    (ψ : D → ZMod 2) (hψ : Continuous ψ) (ha : ∀ g t, ψ (g * t) = ψ g + ψ t)
    (hv : ∀ g ∈ U.inertiaSubgroup K, ∀ hg : g.val ∈ D, IsPElement 2 g.val → ψ ⟨g.val, hg⟩ = 0) :
    ∀ g ∈ U.inertiaSubgroup K, ∀ hg : g.val ∈ D, ψ ⟨g.val, hg⟩ = 0 := by
  let H := inertiaGroupInAut K U ⊓ D.toSubgroup
  let f := Subgroup.inclusion (show H ≤ D.toSubgroup from inf_le_right)
  intro g hg hd
  have hc : IsClosed (H : Set Gal(A/K)) := (inertiaGroupInAut_isClosed K U).inter D.isClosed
  refine vanish_of_primary H hc (fun t ↦ ψ (f t)) (hψ.comp ?_) (fun a b ↦ ha (f a) (f b)) ?_
    ⟨g.val, ⟨g, hg, rfl⟩, hd⟩
  · exact continuous_subtypeVal.subtype_mk _
  · rintro ⟨_, ⟨t, ht, rfl⟩, hd⟩ hp
    exact hv t ht hd hp

end Nyll.NeukirchUchida.Rigid
