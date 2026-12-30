/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.VerticalRoots
public import Nyll.NeukirchUchida.Rigid.VerticalPrime
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Nontrivial quadratic cyclotomic action in every open subgroup

Distinct odd primes give distinct kernels. Only finitely many subgroups
can contain a given open subgroup, so the auxiliary prime can be taken
arbitrarily large.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic

private theorem finite_overgroups {G : Type*} [Group G] (H : Subgroup G) [Finite (G ⧸ H)] :
    Finite (Set.Ici H) := by
  let e (J : Set.Ici H) := (QuotientGroup.mk : G → G ⧸ H) '' (J.val : Set G)
  have he (J : Set.Ici H) (g : G) : (g : G ⧸ H) ∈ e J ↔ g ∈ J.val := by
    refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    rintro ⟨x, hx, he⟩
    have hh : x⁻¹ * g ∈ H := QuotientGroup.eq.mp he
    simpa only [mul_inv_cancel_left] using J.val.mul_mem hx ((Set.mem_Ici.mp J.property) hh)
  refine Finite.of_injective e fun I J h ↦ Subtype.ext (Subgroup.ext fun g ↦ ?_)
  rw [← he, ← he, h]

/-- Choose an arbitrarily large prime where Frobenius at q has square
cyclotomic exponent while an element of the given open subgroup has
nonsquare exponent. -/
theorem open_vertical_prime {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    (U : OpenSubgroup Gal(Ω/ℚ)) {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ N < p ∧ q ^ ((p - 1) / 2) ≡ 1 [MOD p] ∧
      ∃ g ∈ U, ¬Fixes (g ^ ((p - 1) / 2)) p := by
  classical
  let T := {p : ℕ | p.Prime ∧ 2 < p ∧ N < p ∧ q ^ ((p - 1) / 2) ≡ 1 [MOD p]}
  have hi : T.Infinite := by
    intro hf
    obtain ⟨m, hm⟩ := hf.bddAbove
    obtain ⟨p, hp, h₂, hN, he⟩ := vertical_prime hq (max N m)
    exact (lt_of_le_of_lt (le_max_right _ _) hN).not_ge
      (hm (show p ∈ T from ⟨hp, h₂, (le_max_left _ _).trans_lt hN, he⟩))
  have hk (p : T) : ∃ H : Subgroup Gal(Ω/ℚ), ∀ g,
      g ∈ H ↔ Fixes (g ^ ((p.val - 1) / 2)) p.val := by
    have : NeZero p.val := ⟨p.property.1.ne_zero⟩
    exact power_kernel _ _
  choose H hH using hk
  by_contra! h
  have hU (p : T) : U.toSubgroup ≤ H p := fun g hg ↦ (hH p g).mpr
    (h _ p.property.1 p.property.2.1 p.property.2.2.1 p.property.2.2.2 g hg)
  have := finite_overgroups U.toSubgroup
  apply hi
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (fun p : T ↦ (⟨H p, hU p⟩ : Set.Ici U.toSubgroup)) ?_
  intro p r he
  apply Subtype.ext
  by_contra hn
  obtain ⟨g, hg, hr⟩ := separate_cyclotomic Ω p.property.1 p.property.2.1 r.property.1 hn
  apply hg
  rw [← hH, show H p = H r from congrArg Subtype.val he, hH]
  exact hr.pow _

end Nyll.NeukirchUchida.Rigid
