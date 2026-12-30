/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalSumMap
public import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyWidePullbackBase
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorAffineRepresentableUnconditional
public import StacksFrontier.AlgebraicGeometry.Limits.AffineFromFiniteSurjective

/-! # Affineness of the divisor scheme for an affine curve -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- The sum morphism exhibits the divisor scheme as a finite surjective image of an affine. -/
theorem IsUniversal.isAffine {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] {f : 𝒞 ⟶ S}
    [IsSeparated f] [SmoothOfRelativeDimension 1 f] {r : ℕ}
    {Y : Scheme.{u}} {y : Y ⟶ S} {D : RelEffCartierDiv f r y} (h : D.IsUniversal) :
    IsAffine Y := by
  have : IsAffineHom (fibrePowOver.toBase f r) :=
    MorphismProperty.widePullback_base (P := @IsAffineHom) (fun _ : Fin r => 𝒞)
      (fun _ => f) (fun _ => inferInstance)
  have : IsAffine (fibrePowOver f r) := isAffine_of_isAffineHom (fibrePowOver.toBase f r)
  obtain ⟨σ, _, _, finite, _, _, surjective, _⟩ := h.exists_sumMap
  exact Stacks.AffineFromFiniteSurjective.isAffine_of_finite_surjective σ

theorem exists_isUniversal_of_isAffine
    {𝒞 S : Scheme.{u}} [IsAffine 𝒞] [IsAffine S] (f : 𝒞 ⟶ S)
    [IsSeparated f] [SmoothOfRelativeDimension 1 f] (r : ℕ) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (y : Y ⟶ S) (Duniv : RelEffCartierDiv f r y),
      Duniv.IsUniversal := by
  have : IsAffine (Over.mk f).left := inferInstanceAs (IsAffine 𝒞)
  obtain ⟨⟨H, rep⟩⟩ :=
    Stacks.Hilbert.exists_representsHilbertFunctorOfRank_of_isAffine_of_isAffine (Over.mk f) r
  have universal := isUniversal_of_hilbertFamily (f := f) rep
  exact ⟨H.left, universal.isAffine, H.hom, _, universal⟩

end AlgebraicGeometry.RelEffCartierDiv
