/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Quasicoherent.IsoFromTildeGammaPushforward
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordProjectiveKer
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.LinearEquivSectionsBaseChange
public import Nyll.SchemeTheory.Modules.Quasicoherent.IsoBaseChangeSectionsIsoFromTildeGamma
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeIsomorphism
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction

/-! # Affine base change for a locally trivial module -/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

theorem isIso_baseChangeHom_of_isAffineHom
    {X T X' T' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}
    (hcart : IsPullback g' π' π ψ) [IsAffineHom π] (F : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅
        SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    IsIso ((baseChangeNatTrans hcart.w).app F) := by
  have : F.IsQuasicoherent := F.isQuasicoherent_of_locallyTrivial htriv
  exact Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom hcart F

end AlgebraicGeometry.Scheme.Modules
