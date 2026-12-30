/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme

/-! # Generic nonvanishing of a nonzero section -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.genericPoint_notMem_support_zeroSchemeIdeal
    {X : Scheme.{u}} [IsIntegral X] {M : X.Modules} (hM : IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0) :
    genericPoint X ∉ (zeroSchemeIdeal s).support := by
  intro genericZero
  have everywhere : (zeroSchemeIdeal s).support = ⊤ := by
    apply top_unique
    intro x _
    exact (genericPoint_specializes x).mem_closed (zeroSchemeIdeal s).support.isClosed genericZero
  exact hs ((hM.zeroSchemeIdeal_eq_bot_iff s).mp
    (Scheme.IdealSheafData.support_eq_top_iff.mp everywhere))

end AlgebraicGeometry.Scheme.Modules
