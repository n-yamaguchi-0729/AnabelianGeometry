/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerComparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso

/-! # Determinants commute with pullback -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The determinant construction takes the degree n piece of the sheafified
sectionwise exterior algebra. Tags 01CG and 01CI identify its pullback
without any freeness condition on the input sheaf. -/
theorem nonempty_pullback_det_piece {X Y : Scheme.{u}} (ψ : X ⟶ Y) (n : ℕ) (E : Y.Modules) :
    Nonempty ((pullback ψ).obj (det n E) ≅ det n ((pullback ψ).obj E)) := by
  have source := SheafOfModules.isExteriorAlgebra_sectionwiseExteriorAlgebra_val
    (Osharp := Y.sheaf) E
  have target := SheafOfModules.isExteriorAlgebra_sectionwiseExteriorAlgebra_val
    (Osharp := X.sheaf) ((pullback ψ).obj E)
  exact ⟨(Stacks.PullbackExteriorAlgebra.exteriorAlgebraPullbackIso
    ψ.toLRSHom.toShHom _ _ _ _ source target).app (n : ℤ)⟩

theorem nonempty_pullback_det_iso_det_pullback
    {X Y : Scheme.{u}} (ψ : X ⟶ Y) (n : ℕ) {E : Y.Modules} (_hE : Scheme.Modules.IsLocallyFreeOfRank
      n E) :
    Nonempty ((Scheme.Modules.pullback ψ).obj (Scheme.Modules.det n E) ≅
      Scheme.Modules.det n ((Scheme.Modules.pullback ψ).obj E)) :=
  nonempty_pullback_det_piece ψ n E

end AlgebraicGeometry.Scheme.Modules
