/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilFiniteValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilMarkedValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilSecondPair

/-!
# Scalar rigidity from a pencil and a compatible pair of automorphisms

A second pair of marks is supplied by compatible automorphisms of the
two compact curves. The locus of the poles of the pencil may include
a marked point. No assumption about rational two-torsion is needed.
-/

public section

namespace AlgebraicCurve.Modulus.MatchesNormalizedValues

open Divisor

variable {K F G : Type*} [Field K] [IsAlgClosed K] [Field F] [Field G]
  [Algebra K F] [Algebra K G] [IsCurveOver K F] [IsCurveOver K G]

/-- A normalized pencil and one compatible pair of automorphisms carrying
the marks into distinct nonzero finite fibers determine the field law. -/
theorem map_add_of_pencil
    {e : Place K F ≃ Place K G} {p q : Place K F} {ρ : K ≃* K}
    (h : MatchesNormalizedValues e p q ρ)
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    {D : Divisor K F} (hD : 0 ≤ D)
    (hℓ : ∀ w, ell (Finsupp.domCongr e D - Finsupp.single w 1) = 1)
    {x : F} {y : G} (hx : x ∈ LSpace D) (hy : y ∈ LSpace (Finsupp.domCongr e D))
    (hx₀ : p.HasValue x 0) (hy₀ : (e p).HasValue y 0)
    (hxq : q.ord x < 0) (hyq : (e q).ord y < 0)
    (σ : F ≃ₐ[K] F) (τ : G ≃ₐ[K] G) (hc : ∀ v, e (σ • v) = τ • e v)
    {u : K} (hu : u ≠ 1) (hu₀ : u ≠ 0)
    (hxu : (σ • p).HasValue x u)
    (hx₁ : (σ • q).HasValue x 1) (hy₁ : (e (σ • q)).HasValue y 1) :
    ∀ a b, ρ (a + b) = ρ a + ρ b := by
  have hv := h.pencil hpr hD hℓ hx hy hx₀ hy₀ hxq hyq hx₁ hy₁
  apply (h.move σ τ hc).map_add_of_second_pair hu hu₀ hxu hx₁ (hv _ _ hxu) hy₁
  intro t w
  obtain ⟨v, ht⟩ := Place.exists_hasValue_of_pole hxq t
  have hn : x ≠ algebraMap K F t := by
    intro he
    rw [he, q.ord_algebraMap] at hxq
    exact lt_irrefl _ hxq
  have hn' : y ≠ algebraMap K G (ρ t) := by
    intro he
    rw [he, Place.ord_algebraMap] at hyq
    exact lt_irrefl _ hyq
  exact ord_sub_value_of_complete_pencil e hpr hD hℓ hx hy hn hn' ht (hv v t ht) w

end AlgebraicCurve.Modulus.MatchesNormalizedValues
