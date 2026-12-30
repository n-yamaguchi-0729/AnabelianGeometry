/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme

/-! # Pullback vanishing on a reduced test scheme -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.pullback_zero_iff_image_in_support
    {X Y : Scheme.{u}} [IsReduced Y] {M : X.Modules} (line : IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (f : Y ⟶ X) :
    pullbackUnitHom f s = 0 ↔ ∀ y : Y, f y ∈ (zeroSchemeIdeal s).support := by
  rw [← (line.pullback f).zeroSchemeIdeal_eq_bot_iff, ← line.comap_zeroSchemeIdeal,
    ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
  constructor
  · intro full y
    change y ∈ (zeroSchemeIdeal s).support.preimage f.continuous
    rw [full]
    trivial
  · exact fun all => top_unique fun y _ => all y

theorem IsInvertible.pullbackSection_eq_zero_iff_mem_support
    {k : Type u} [Field k] {X : Scheme.{u}} {M : X.Modules} (hM : IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (z : Spec (CommRingCat.of k) ⟶ X) :
    pullbackUnitHom z s = 0 ↔
      z.base (IsLocalRing.closedPoint k) ∈ (zeroSchemeIdeal s).support := by
  rw [hM.pullback_zero_iff_image_in_support]
  refine ⟨fun all => all (IsLocalRing.closedPoint k), fun atPoint y => ?_⟩
  rw [Subsingleton.elim y (IsLocalRing.closedPoint k)]
  exact atPoint

end AlgebraicGeometry.Scheme.Modules
