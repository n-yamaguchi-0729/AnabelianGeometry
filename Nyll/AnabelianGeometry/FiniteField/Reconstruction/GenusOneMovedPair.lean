/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOnePencilFiber
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilMatchingOrders

/-!
# Moving both marks in genus one

The degree-two pencil through the first mark and one auxiliary point
provides a deck automorphism. There is only one exceptional choice
that could fix the second mark.
-/

public section

namespace AlgebraicCurve.DoublePencil

open Divisor

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Field G]
  [Algebra K F] [Algebra K G] [IsCurveOver K F] [IsCurveOver K G]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K G]

/-- A pair of distinct simple poles on each curve realizes a pair of
deck transformations intertwined by the given correspondence. -/
theorem exists_deck_pair {e : Place K F ≃ Place K G}
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (hg : genusFF K F = 1) (hg' : genusFF K G = 1)
    {p r : Place K F} (hpr' : p ≠ r) :
    ∃ (σ : F ≃ₐ[K] F) (τ : G ≃ₐ[K] G), σ • p = r ∧ σ • r = p ∧
      (∀ v, e (σ • v) = τ • e v) ∧
      ∀ v : Place K F, σ • v = v → IsPrincipal (pair v v - pair p r) := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨z, hz⟩ := ((Set.finite_singleton r).insert p).exists_notMem
  obtain ⟨x, hx, _⟩ := exists_coordinate hg hpr'
    (show z ≠ p from fun he => hz (Or.inl he)) (show z ≠ r from fun he => hz (Or.inr he))
  have hn : x ≠ 0 := fun he => hx.transcendental (he.symm ▸ isAlgebraic_zero)
  obtain ⟨y, _, ho⟩ := exists_matching_orders hpr hn
  have hy := hx.transport ho
  obtain ⟨σ, _, hs, hσ⟩ := hx.exists_deck
  obtain ⟨τ, _, _, hτ⟩ := hy.exists_deck
  have hi : σ • r = p := by
    refine Or.resolve_left ((hσ r p).mp (Or.inr ?_)) hpr'.symm
    exact ⟨by rw [hx.right]; decide, by rw [hx.left]; decide⟩
  refine ⟨σ, τ, hs, hi, Place.deck_smul_eq_of_samePencilFiber σ τ hσ hτ ?_, ?_⟩
  · refine Place.samePencilFiber_iff_of_complete hpr (pair_nonneg p r) ?_ hx.mem ?_
      hx.transcendental hy.transcendental ho
    · intro w
      rw [pair_domCongr]
      exact ell_pair_sub_point hg' _ _ _
    · rw [pair_domCongr]
      exact hy.mem
  · intro v hfix
    obtain ⟨w, hw, _⟩ := existsUnique_partner hg p r v
    have he := (hσ v w).mp (hx.same_of_partner hg hw)
    rw [hfix, or_self] at he
    exact he.symm ▸ hw

/-- Move both marks out of the original pair by one compatible pair
of curve automorphisms. This also works in characteristic two. -/
theorem exists_disjoint_moved_pair {e : Place K F ≃ Place K G}
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (hg : genusFF K F = 1) (hg' : genusFF K G = 1)
    (p q : Place K F) :
    ∃ (σ : F ≃ₐ[K] F) (τ : G ≃ₐ[K] G), (∀ v, e (σ • v) = τ • e v) ∧
      σ • p ≠ p ∧ σ • p ≠ q ∧ σ • q ≠ p ∧ σ • q ≠ q := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨w, _, hw⟩ := existsUnique_partner hg q q p
  obtain ⟨r, hr⟩ :=
    (((Set.finite_singleton w).insert q).insert p).exists_notMem
  have hrp : r ≠ p := fun he => hr (Or.inl he)
  have hrq : r ≠ q := fun he => hr (Or.inr (Or.inl he))
  have hrw : r ≠ w := fun he => hr (Or.inr (Or.inr he))
  obtain ⟨σ, τ, hσ, hi, hc, hfix⟩ := exists_deck_pair hpr hg hg' hrp.symm
  refine ⟨σ, τ, hc, hσ.trans_ne hrp, hσ.trans_ne hrq, ?_, ?_⟩
  · intro he
    exact hrq (MulAction.injective σ (hi.trans he.symm))
  · intro he
    apply hrw
    apply hw r
    have ha := (Divisor.principal (K := K) (F := F)).neg_mem
      (mem_principal.mpr (hfix q he))
    rw [neg_sub] at ha
    exact mem_principal.mp ha

end AlgebraicCurve.DoublePencil
