/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalSumMap
public import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyWidePullbackBase
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.SeparatedDescent
public import StacksFrontier.AlgebraicGeometry.Morphisms.Surjective.QuasiCompact

/-! # Descent of geometric properties from the ordered sum cover -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

section Descent

variable {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r : ℕ} {Y : Scheme.{u}} {y : Y ⟶ S} {Duniv : RelEffCartierDiv f r y}

/-- Pass a property of the curve to the ordered fibre power, then descend to the divisor scheme. -/
theorem IsUniversal.descend_sumCover (hU : Duniv.IsUniversal)
    (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    (h : P f) {Q : Prop}
    (descend : ∀ (σ : fibrePowOver f r ⟶ Y) [IsFinite σ] [Flat σ]
      [LocallyOfFinitePresentation σ] [Surjective σ], P (σ ≫ y) → Q) : Q := by
  obtain ⟨σ, eq, _, finite, flat, presentation, surjective, _⟩ := hU.exists_sumMap
  apply descend σ
  rw [eq]
  exact MorphismProperty.widePullback_base (P := P) (fun _ : Fin r => 𝒞) (fun _ => f) (fun _ => h)

/-- A finite flat surjection reflects finite type and separatedness of the target over the base. -/
private theorem descendFiniteTypeSeparated {X : Scheme.{u}} (σ : X ⟶ Y) (y : Y ⟶ S)
    [IsFinite σ] [Flat σ] [LocallyOfFinitePresentation σ] [Surjective σ]
    [LocallyOfFiniteType (σ ≫ y)] [QuasiCompact (σ ≫ y)] [IsSeparated (σ ≫ y)] :
    LocallyOfFiniteType y ∧ QuasiCompact y ∧ IsSeparated y :=
  by
    let e : Over.mk (σ ≫ y) ⟶ Over.mk y := Over.homMk σ rfl
    have : Surjective e.left := inferInstanceAs (Surjective σ)
    have : UniversallyClosed e.left := inferInstanceAs (UniversallyClosed σ)
    have : IsSeparated (Over.mk (σ ≫ y)).hom := ‹IsSeparated (σ ≫ y)›
    exact ⟨locallyOfFiniteType_of_comp_of_fppf σ y, quasiCompact_of_comp_surjective σ y,
      isSeparated_of_surjective_universallyClosed e⟩

theorem IsUniversal.finiteTypeSeparated [QuasiCompact f] (hU : Duniv.IsUniversal) :
    LocallyOfFiniteType y ∧ QuasiCompact y ∧ IsSeparated y := by
  have : Smooth f := SmoothOfRelativeDimension.smooth (n := 1) (f := f)
  let ft : MorphismProperty Scheme.{u} := @LocallyOfFiniteType
  let qc : MorphismProperty Scheme.{u} := @QuasiCompact
  let sep : MorphismProperty Scheme.{u} := @IsSeparated
  have : (ft ⊓ qc).IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : (ft ⊓ qc).IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have : (ft ⊓ qc ⊓ sep).IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : (ft ⊓ qc ⊓ sep).IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  refine hU.descend_sumCover (ft ⊓ qc ⊓ sep)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  intro σ _ _ _ _ h
  change (LocallyOfFiniteType (σ ≫ y) ∧ QuasiCompact (σ ≫ y)) ∧ IsSeparated (σ ≫ y) at h
  obtain ⟨⟨finiteType, compact⟩, separated⟩ := h
  exact descendFiniteTypeSeparated σ y

end Descent

theorem IsUniversal.isProper
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
    [IsLocallyNoetherian S] {r : ℕ} {Y : Scheme.{u}} {y : Y ⟶ S}
    {Duniv : RelEffCartierDiv f r y} (hU : Duniv.IsUniversal) : IsProper y := by
  refine hU.descend_sumCover @IsProper inferInstance ?_
  intro σ _ _ _ _ proper
  obtain ⟨ft, _, sep⟩ := descendFiniteTypeSeparated σ y
  exact isProper_of_isProper_of_surjective σ y (σ ≫ y) rfl

end AlgebraicGeometry.RelEffCartierDiv
