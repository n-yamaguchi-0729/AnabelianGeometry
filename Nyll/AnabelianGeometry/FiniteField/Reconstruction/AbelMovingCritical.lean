/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalEquation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingTheta

/-! # Detecting a second critical pair in a constructible family -/

public section

universe u

namespace AlgebraicCurve.Constructible.DivisorFamily

open Divisor LSpace

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {D E : I → Divisor K F} {W : Divisor K F}


theorem gauss_section (R : Place K F) (h : DivisorFamily x D)
    {a : I → LSpace W} (ha : LinearFamily x a) :
    Family x (fun i => IsGaussSection (D i) (a i)) := by
  unfold IsGaussSection
  refine ha.value.zero.compl.inter ?_
  apply h.exists_in_space R
  intro J B _ _ y v f hv hf
  apply ((const y W).sub (h.subst hv)).exists_in_space R
  intro L C _ _ z u g hu hg
  exact ((ha.value.subst (hv.comp hu)).rational).equal ((hf.subst hu).mul hg)

theorem critical (R : Place K F) (W : Divisor K F) (h : DivisorFamily x D)
    (he : DivisorFamily x E) {P Q : I → Place K F} (hp : PointFamily x P)
    (hq : PointFamily x Q) : Family x (fun i => IsCriticalPair (D i) (E i) W (P i) (Q i)) := by
  unfold IsCriticalPair
  apply Family.exists_section R W
  intro J B _ _ y v a hv ha
  apply Family.exists_section R W
  intro L C _ _ z u b hu hb
  have h₁ := (h.sub (point R hp)).sub (point R hq)
  have h₂ := (he.sub (point R hp)).add (point R hq)
  have ht := hv.comp hu
  have hp' := hp.subst ht
  have hq' := hq.subst ht
  have ha' := ha.subst hu
  refine ((h₁.subst ht).gauss_section R ha').inter
    (((h₂.subst ht).gauss_section R hb).inter ?_)
  exact (((ha'.evalAtPoint hp').mul (hb.evalAtPoint hq')).add
    ((ha'.evalAtPoint hq').mul (hb.evalAtPoint hp'))).zero

/-- The exceptional event left over in the opposite-ratio test. -/
theorem other_critical (R : Place K F) (W : Divisor K F) (h : DivisorFamily x D)
    (he : DivisorFamily x E) {P : I → Place K F} (hp : PointFamily x P) :
    Family x (fun i => ∃ U V, (U, V) ∈ thetaFiber (D i) (E i) ∧
      IsCriticalPair (D i) (E i) W U V ∧ U ≠ P i) := by
  apply Family.exists_point R
  intro J B _ _ y v U hv hu
  apply Family.exists_point R
  intro L C _ _ z w V hw hV
  have ht := hv.comp hw
  have hu' := hu.subst hw
  have hd' := h.subst ht
  have he' := he.subst ht
  exact (hd'.theta_fiber R he' hu' hV).inter
    ((hd'.critical R W he' hu' hV).inter (hu'.equal R (hp.subst ht)).compl)

end AlgebraicCurve.Constructible.DivisorFamily
