/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Descent.ToDescentDataMapBijective
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.ZariskiEssSurj

/-! # Module descent for an open cover -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem isStackFor_openCover (Y : Scheme.{u}) (𝒰 : Y.OpenCover) :
    ((pseudofunctor.{u}).comp Bicategory.Adj.forget₁).IsStackFor (Presieve.ofArrows 𝒰.X 𝒰.f) := by
  let ff := Stacks.Descent.fullyFaithfulToDescentData (f := 𝒰.f) 𝒰.iSup_opensRange
  rw [Pseudofunctor.isStackFor_ofArrows_iff]
  exact {
    faithful := ff.faithful
    full := ff.full
    essSurj := Stacks.Descent.essSurj_toDescentData_zariski 𝒰.f 𝒰.iSup_opensRange }

end AlgebraicGeometry.Scheme.Modules
