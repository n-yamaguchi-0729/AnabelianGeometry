/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOneMovedPair
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOneSeparatedValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilScalarRigidity

/-!
# Recovering the coefficient field from two marked points in genus one

The pencil and the translation of the marks needed for scalar rigidity
are both constructed from the ordinary principal divisor correspondence.
-/

public section

namespace AlgebraicCurve.Modulus.MatchesNormalizedValues

open Divisor DoublePencil

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Field G]
  [Algebra K F] [Algebra K G] [IsCurveOver K F] [IsCurveOver K G]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K G]
  {e : Place K F ≃ Place K G} {p q : Place K F} {ρ : K ≃* K}

/-- Genus one with two distinct marked points recovers the field law. -/
theorem map_add_of_genus_one (h : MatchesNormalizedValues e p q ρ)
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (hg : genusFF K F = 1) (hg' : genusFF K G = 1) (hpq : p ≠ q) :
    ∀ a b, ρ (a + b) = ρ a + ρ b := by
  obtain ⟨σ, τ, hc, hrp, hrq, hsp, hsq⟩ := exists_disjoint_moved_pair hpr hg hg' p q
  obtain ⟨Q, x, u, _, hx, h₀, hx₁, hxu, hu₀, hu⟩ :=
    exists_separating_coordinate hg hpq hrp hrq hsp hsq ((MulAction.injective σ).ne hpq)
      Set.finite_empty
  obtain ⟨y, hy₁, ho⟩ := exists_matching_normalization hpr hx₁
  have hy := hx.transport ho
  exact h.map_add_of_pencil hpr (pair_nonneg q Q)
    (fun w => by rw [pair_domCongr]; exact ell_pair_sub_point hg' _ _ w) hx.mem
    (by rw [pair_domCongr]; exact hy.mem) h₀
    (hasValue_zero_of_orders (hx₁.ne_zero one_ne_zero) h₀ (ho p))
    (by rw [hx.left]; decide) (by rw [hy.left]; decide) σ τ hc hu hu₀ hxu hx₁ hy₁

/-- Vary the second pole, keeping a common scalar map for all the pencils. -/
theorem exists_matching_split_poles (h : MatchesNormalizedValues e p q ρ)
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (hg : genusFF K F = 1) (hg' : genusFF K G = 1) (hpq : p ≠ q)
    {S : Set (Place K F)} (hS : S.Finite) :
    ∃ (Q : Place K F) (x : F) (y : G), Q ∉ S ∧ SplitPoles x q Q ∧
      SplitPoles y (e q) (e Q) ∧ (∀ v, (e v).ord y = v.ord x) ∧
      ∀ v a, Place.HasValue v x a → (e v).HasValue y (ρ a) := by
  obtain ⟨σ, _, _, hrp, hrq, hsp, hsq⟩ := exists_disjoint_moved_pair hpr hg hg' p q
  obtain ⟨Q, x, _, hQ, hx, h₀, hx₁, _⟩ :=
    exists_separating_coordinate hg hpq hrp hrq hsp hsq ((MulAction.injective σ).ne hpq) hS
  obtain ⟨y, hy₁, ho⟩ := exists_matching_normalization hpr hx₁
  have hy := hx.transport ho
  refine ⟨Q, x, y, hQ, hx, hy, ho, ?_⟩
  exact h.pencil hpr (pair_nonneg q Q)
    (fun w => by rw [pair_domCongr]; exact ell_pair_sub_point hg' _ _ w) hx.mem
    (by rw [pair_domCongr]; exact hy.mem) h₀
    (hasValue_zero_of_orders (hx₁.ne_zero one_ne_zero) h₀ (ho p))
    (by rw [hx.left]; decide) (by rw [hy.left]; decide) hx₁ hy₁

end AlgebraicCurve.Modulus.MatchesNormalizedValues
