/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCurveParameter
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPointQuantifiers

/-! # Places as constructible one-dimensional parameters -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  [IsAlgClosed K] [Algebra.EssFiniteType K F]

/-- Curve parameters tested on a common affine chart. The chart is chosen independently
of the particular conditions under consideration. -/
noncomputable def placeParameter (R : Place K F) : CurveParameter K (Place K F) where
  varies x P := PointFamily x P
  fixed x P := PointFamily.const x P
  subst h hv := PointFamily.subst h hv
  project h := Family.exists_point R h
  generalizePoint h := Family.eventually_point R h
  dichotomy {p} h := by
    obtain ⟨S, _, hs⟩ := exists_chart R ∅
    have hh := h (fun P : chart K S => P.val) hs.point_family
    rcases hh.dichotomy (character_generic K S) with h₁ | h₂
    · exact Or.inl ((eventually_on_chart_iff S (p := p)).mp h₁)
    · exact Or.inr ((eventually_on_chart_iff S (p := fun P => ¬p P)).mp h₂)
  swap {p} h := by
    obtain ⟨S, _, hs⟩ := exists_chart R ∅
    have : Infinite (chart K S) := infinite_chart R S
    let y := character K S
    have he : (∀ᶠ P : chart K S in cofinite, ∀ᶠ Q in cofinite, p P.val Q) ↔
        ∀ᶠ Q in cofinite, ∀ᶠ P : chart K S in cofinite, p P.val Q :=
      IsChart.eventually_swap (S := S) (p := fun P Q => p P.val Q) R (character_generic K S)
        (h (fun z : chart K S × chart K S => z.1.val)
          (fun z : chart K S × chart K S => z.2.val)
          (hs.point_family.subst (Coordinates.fst y y))
          (hs.point_family.subst (Coordinates.snd y y)))
    exact (eventually_on_chart_iff S (p := fun P => ∀ᶠ Q in cofinite, p P Q)).symm.trans
      (he.trans (eventually_congr
        (Eventually.of_forall fun Q => eventually_on_chart_iff S (p := fun P => p P Q))))

end AlgebraicCurve.Constructible
