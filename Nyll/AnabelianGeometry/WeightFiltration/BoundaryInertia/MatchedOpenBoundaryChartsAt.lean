module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCofinalAssembly

/-! # Matched charts on one open arithmetic section -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

attribute [local instance] FiniteBoundaryPlaceChart.baseField FiniteBoundaryPlaceChart.lowerField
  FiniteBoundaryPlaceChart.upperField FiniteBoundaryPlaceChart.baseLower
  FiniteBoundaryPlaceChart.baseUpper FiniteBoundaryPlaceChart.fieldExtension
  FiniteBoundaryPlaceChart.scalarTower FiniteBoundaryPlaceChart.finiteExtension
  FiniteBoundaryPlaceChart.galoisExtension

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

variable (sigma sigma' : Set ℕ)
  {P P' : Type u} [Group P] [Group P'] [TopologicalSpace P] [TopologicalSpace P']
  [IsTopologicalGroup P] [IsTopologicalGroup P'] [T2Space P] [T2Space P']
  [CompactSpace P] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)

local notation "B" => ArithmeticAbelianQuotient sigma sigma' π
local notation "p" => arithmeticAbelianProjection sigma sigma' π
local notation "p'" => arithmeticAbelianProjection sigma sigma' π'
local notation "A" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p)
local notation "A'" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p')
local notation "section'" => abelianFirstCoverSectionOfMarked sigma sigma' π π' e he

omit [CompactSpace P] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P'] [T2Space Γ] in
/-- The cofinal comparison asks for these matched charts on every open section. -/
theorem matchedOpenBoundaryCharts_iff_forall {S T : Type} (I : S → Subgroup A)
    (J : T → Subgroup A') :
    MatchedOpenBoundaryCharts sigma sigma' π π' e he I J ↔
      ∀ U, MatchedOpenBoundaryChartsAt sigma sigma' π π' e he I J U :=
  Iff.rfl

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
