/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelAffineChart
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartFilters
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenericProjection

/-! # Quantifying over all places and exchanging generic choices -/

public section

namespace AlgebraicCurve.Constructible.IsChart

open Filter

variable {K F I A : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] {S : Finset F}
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  {p : I → Place K F → Prop}

theorem exists_place (h : IsChart K S)
    (hp : Family (box x (character K S)) (fun iP => p iP.1 iP.2.val))
    (he : ∀ P ∉ chart K S, Family x (fun i => p i P)) :
    Family x (fun i => ∃ P, p i P) :=
  Family.exists_place (hp.exists_right h.bijective.surjective) he

theorem forall_place (h : IsChart K S)
    (hp : Family (box x (character K S)) (fun iP => p iP.1 iP.2.val))
    (he : ∀ P ∉ chart K S, Family x (fun i => p i P)) :
    Family x (fun i => ∀ P, p i P) := by
  refine (h.exists_place (p := fun i P => ¬p i P) hp.compl
    (fun P hP => (he P hP).compl)).compl.congr ?_
  intro i
  simp only [not_exists, not_not]

theorem eventually_place (h : IsChart K S) (R : Place K F)
    (hp : Family (box x (character K S)) (fun iP => p iP.1 iP.2.val)) :
    Family x (fun i => ∀ᶠ P in cofinite, p i P) := by
  have : Infinite (chart K S) := infinite_chart R S
  exact (hp.eventually_right (character_generic K S) h.bijective.surjective).congr
    fun i => eventually_on_chart_iff S (p := p i)

theorem eventually_swap {l : Filter I} [l.NeBot] (R : Place K F) (hx : Generic x l)
    (hp : Family (box x (character K S)) (fun iP => p iP.1 iP.2.val)) :
    (∀ᶠ i in l, ∀ᶠ P in cofinite, p i P) ↔
      ∀ᶠ P in cofinite, ∀ᶠ i in l, p i P := by
  have : Infinite (chart K S) := infinite_chart R S
  refine (eventually_congr (Eventually.of_forall
    (fun i => (eventually_on_chart_iff S (p := p i)).symm))).trans ?_
  exact (hp.eventually_swap hx (character_generic K S)).trans
    (eventually_on_chart_iff S (p := fun P => ∀ᶠ i in l, p i P))

end AlgebraicCurve.Constructible.IsChart
