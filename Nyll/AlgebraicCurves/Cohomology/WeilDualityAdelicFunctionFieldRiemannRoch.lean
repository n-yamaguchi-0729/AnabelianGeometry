/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusReachedAtEq
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-! # Adelic duality from simultaneous vanishing

Above a divisor attaining the Riemann genus, the adelic index vanishes.
Choose such a divisor also strictly above the canonical divisor. Both
dimension formulas now compute the same genus directly.
-/

public section

namespace AlgebraicCurve

theorem weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hRR : FunctionFieldRiemannRoch K F) (hSG : StichtenothGenusExists K F) :
    WeilDualityAdelic K F := by
  classical
  intro _ _ _ ω hω D
  obtain ⟨places, finite, γ, base, attained⟩ := hSG
  let p := Classical.choice places
  let C := canonicalDivisorOf hω
  let E := base ⊔ (C + Finsupp.single p 1)
  have difference : 0 ≤ E - (C + Finsupp.single p 1) := sub_nonneg.mpr le_sup_right
  have deg := Divisor.degree_nonneg_of_nonneg (D := E - (C + Finsupp.single p 1)) difference
  have : Module.Finite K p.ResidueField := IsCurveOver.finiteResidue p
  have pos : 0 < p.deg := Module.finrank_pos
  rw [map_sub, map_add, Divisor.degree_single, one_mul] at deg
  have vanishes : ell (C - E) = 0 := ell_eq_zero_of_degree_neg (by rw [map_sub]; omega)
  have euler := hRR hω E
  change (ell E : ℤ) - ell (C - E) = _ at euler
  rw [vanishes] at euler
  have same := attained.eq_of_ge (show base ≤ E from le_sup_left)
  have index := (indexOfSpecialty_eq_of_genusReached attained D).2
  have rr := hRR hω D
  omega

end AlgebraicCurve
