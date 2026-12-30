/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.EssentialFiniteness
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # Graphs on finite separable correspondences -/

@[expose] public section

universe u

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

variable {K F G : Type u} [Field K] [Field F] [Algebra K F] [Field G] [Algebra K G]

/-- One common covering field, with a finite collection of second projections,
accounts for the graph outside a finite set of source places. -/
def CoveredByCorrespondences (e : Place K F ≃ Place K G) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : IsCurveOver K L)
    (_ : Algebra.EssFiniteType K L) (ι : Type u) (_ : Finite ι)
    (f : F →ₐ[K] L) (g : ι → G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : ∀ i, (g i).toRingHom.IsIntegral),
    FiniteAlong K f ∧ (∀ i, FiniteAlong K (g i)) ∧
    SeparableAlong K f ∧ (∀ i, SeparableAlong K (g i)) ∧
    ∀ᶠ P in cofinite, ∃ (i : ι) (W : Place K L),
      W.restrictAlong f hf = P ∧ W.restrictAlong (g i) (hg i) = e P

/-- A graph meeting a finite separable correspondence in infinitely many places
agrees with that correspondence outside a finite set. -/
def GraphPersistence (e : Place K F ≃ Place K G) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
    (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral),
    FiniteAlong K f → FiniteAlong K g →
    SeparableAlong K f → SeparableAlong K g →
    (∃ᶠ W : Place K L in cofinite, e (W.restrictAlong f hf) = W.restrictAlong g hg) →
    ∀ᶠ W : Place K L in cofinite, e (W.restrictAlong f hf) = W.restrictAlong g hg

/-- Restriction of places has finite fibers, hence preserves cofinite conditions. -/
theorem tendsto_restrictAlong_cofinite {L : Type u} [Field L] [Algebra K L]
    [HasPrincipalDivisors K L] (f : F →ₐ[K] L) (hf : f.toRingHom.IsIntegral) :
    Tendsto (fun W : Place K L => W.restrictAlong f hf) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro P
  refine (Place.fiberAlong f hf P).finite_toSet.subset ?_
  exact fun _ h => Place.mem_fiberAlong.mpr h

end AnabelianGeometry.FunctionField
