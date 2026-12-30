/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Density
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Action
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.Polynomial

/-!
# Descent along a section with continuous invariant functions

A function on the cover which becomes continuous on a cofinite open
subset of the base after evaluation on a section is a polynomial in the
parameter. Thus every invariant lies in the base ring.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point

open Polynomial Set

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B]
  [Algebra K[X] B] [IsScalarTower K K[X] B] [IsDomain B] [Algebra.IsIntegral K[X] B]
  [IsAlgClosed K]

/-- If evaluation on one section gives a continuous function on a
punctured line, the element already comes from the polynomial ring. -/
theorem mem_range_of_continuousOn {s : Set ℂ} (hs : s.Finite)
    (a : ℂ → Point K B) (ha : ∀ z ∈ sᶜ, (a z).parameter = z)
    (b : B) (hc : ContinuousOn (fun z => (a z).hom b) sᶜ) :
    ∃ q : K[X], algebraMap K[X] B q = b := by
  obtain ⟨P, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := K[X]) b
  have hroot : ∀ z ∈ sᶜ, P.eval₂ (aeval z : K[X] →ₐ[K] ℂ).toRingHom ((a z).hom b) = 0 :=
    fun z hz => by simpa only [ha z hz] using (a z).eval₂_eq_zero hp
  obtain ⟨q, hq⟩ := exists_polynomial_of_continuous_integral hs _ hc hm hroot
  refine ⟨q, eq_of_eval_eq hs.infinite_compl a ha fun z hz => ?_⟩
  change ((a z).hom.toRingHom.comp (algebraMap K[X] B)) q = _
  rw [comp_algebraMap, ha z hz]
  exact (hq z hz).symm

/-- Invariants of the transitions lie in the base ring. -/
theorem mem_range_of_invariant {G : Type*} [Group G]
    [MulSemiringAction G B] [SMulCommClass G K B] (H : Subgroup G)
    {s : Set ℂ} (hs : s.Finite) (a : ℂ → Point K B)
    (ha : ∀ z ∈ sᶜ, (a z).parameter = z)
    (hc : ∀ f : Point K B → ℂ, Continuous f →
      (∀ g ∈ H, ∀ x, f (g • x) = f x) → ContinuousOn (f ∘ a) sᶜ)
    (b : B) (hb : ∀ g ∈ H, g • b = b) :
    ∃ q : K[X], algebraMap K[X] B q = b := by
  apply mem_range_of_continuousOn hs a ha b
  refine hc (fun x => x.hom b) (continuous_eval b) ?_
  intro g hg x
  rw [smul_hom_apply, hb _ (H.inv_mem hg)]

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point
