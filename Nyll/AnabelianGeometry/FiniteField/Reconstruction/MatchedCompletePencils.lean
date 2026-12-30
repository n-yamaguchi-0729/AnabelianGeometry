/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCyclicGaussTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFiniteCriticalCycle
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MatchedPencilCycles
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ReducedPencilObservations
import Mathlib.Tactic.FinCases

/-! # Matched pencils on the geometric fibers of curves over finite fields -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicCurve.Divisor

open Filter ThetaCycle AnabelianGeometry.FunctionField

variable {k K F G : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Algebra k K] [Algebra.IsAlgebraic k K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field G] [Algebra K G] [IsCurveOver K G] [Algebra.EssFiniteType K G]
  (M : CurveModel K F) {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (π : M.C ≅ Limits.pullback c (specMap k K))
  (hπ : π.hom ≫ Limits.pullback.snd c (specMap k K) = M.toBase)
  (hg : 2 ≤ genusFF K F) (e : Place K F ≃ Place K G)
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)

include hπ hg he

/-- The same finite set of exceptional pencil members suffices for all
three slots of the cyclic relation at the given observation points. -/
theorem eventually_canonical_pencil_cycles {W : Divisor K F} (hw : IsCanonicalClass W) :
    ∃ T : Divisor K F, ell (W - T) = 2 ∧
      ∀ᶠ Q in cofinite, ∀ᶠ P in cofinite, ∀ᶠ R in cofinite,
        PreservesPencilCyclesAt e (W - T) P Q R := by
  obtain ⟨p⟩ := M.nonempty_place
  have hw' := (isCanonicalClass_domCongr_iff e he p W).mpr hw
  obtain ⟨T, ht, hobs⟩ := exists_pencil_reduced_observations p hg hw
  refine ⟨T, ht, ?_⟩
  filter_upwards [hobs] with Q hQ
  filter_upwards [hQ] with P hP
  filter_upwards [hP] with R hR
  obtain ⟨S, hs, h⟩ := hR
  refine ⟨S, hs, ?_⟩
  intro D hd hd' E he₁ he₂ H hh hh' hcyc
  obtain ⟨X, hx⟩ := (h D hd hd').1
  obtain ⟨Y, hy⟩ := (h E he₁ he₂).1
  obtain ⟨⟨Z, hz⟩, hp, hq, hr⟩ := h H hh hh'
  have ht' : ∀ i, ReducedStar (![X, Y, Z] i) := by
    intro i
    fin_cases i
    · exact hx.reduced
    · exact hy.reduced
    · exact hz.reduced
  apply (ReducedGaussMember.cyclicAt_domCongr_iff e he hw hx hy hz hp hq hr).mpr
  apply (criticalCycle_domCongr_iff_of_finiteField M c π hπ e he hw hw' hg ht' ![P, Q, R]).mpr
  exact (ReducedGaussMember.cyclicAt_iff hw hx hy hz hp hq hr).mp hcyc

/-- Preservation of principal divisors suffices for the cyclic test in
a complete pencil, and hence for cofinite matching of two coordinates.
Only the source curve needs a model over the finite field. -/
theorem exists_matched_complete_pencils :
    ∃ (D : Divisor K F) (E : Divisor K G) (x : F) (y : G) (σ : K ≃+* K),
      0 ≤ D ∧ ell D = 2 ∧ x ∈ LSpace D ∧ Transcendental K x ∧
      0 ≤ E ∧ ell E = 2 ∧ y ∈ LSpace E ∧ Transcendental K y ∧
      CofiniteValueCorrespondence σ.toRingHom e x y := by
  obtain ⟨p⟩ := M.nonempty_place
  have : Infinite (Place K F) := IsCurveOver.infinite_places p
  obtain ⟨W, hw⟩ := exists_isCanonicalClass p
  obtain ⟨T, ht, hc⟩ := eventually_canonical_pencil_cycles M c π hπ hg e he hw
  exact exists_matched_pencils_of_cycles e he (W - T) ht hc.frequently

end AlgebraicCurve.Divisor
