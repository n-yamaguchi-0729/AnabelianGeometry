/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Picard.DivisorsOnSmoothCurves
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal

/-! # The Cartier divisor of a section of a separated smooth relative curve -/

@[expose] public section

namespace AlgebraicGeometry.Scheme.Hom

universe u

open CategoryTheory

/-- The image of a section is isomorphic to the base. In relative dimension one
the Stacks criterion for flat, locally quasi-finite subschemes therefore applies. -/
theorem isInvertible_ker_of_comp_eq_id {X T : Scheme.{u}} {p : X ⟶ T}
    [IsSeparated p] [SmoothOfRelativeDimension 1 p]
    (σ : T ⟶ X) (hσ : σ ≫ p = 𝟙 T) : σ.ker.IsInvertible := by
  have : IsClosedImmersion (σ ≫ p) := by rw [hσ]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ p
  have : IsIso (σ.toImage ≫ (σ.ker.subschemeι ≫ p)) := by
    change IsIso (σ.toImage ≫ σ.imageι ≫ p)
    rw [← Category.assoc, σ.toImage_imageι, hσ]
    infer_instance
  have : IsIso (σ.ker.subschemeι ≫ p) := IsIso.of_isIso_comp_left σ.toImage _
  have cart := (isRelativeEffectiveCartierDivisor_iff_locallyQuasiFinite_flat p σ.ker).mpr
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  apply Scheme.IdealSheafData.IsEffectiveCartier.isInvertible
  intro x
  obtain ⟨U, hU, hx, a, reg, gen⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor σ.ker cart.1 x
  exact ⟨⟨U, hU⟩, hx, a, reg, gen⟩

/-- Equip the kernel of a section with its Cartier structure. -/
def sectionEffectiveCartierDivisor {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] (p : S ⟶ X) (hp : p ≫ f = 𝟙 S) :
    Scheme.EffectiveCartierDivisor X :=
  ⟨p.ker, (isInvertible_ker_of_comp_eq_id (p := f) p hp).isEffectiveCartier⟩

theorem sectionEffectiveCartierDivisor_ideal {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] (p : S ⟶ X) (hp : p ≫ f = 𝟙 S) :
    (sectionEffectiveCartierDivisor f p hp).val = p.ker := rfl

end AlgebraicGeometry.Scheme.Hom
