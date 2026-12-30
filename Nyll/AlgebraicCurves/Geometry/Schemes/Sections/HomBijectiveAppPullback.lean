/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap

import Nyll.SchemeTheory.Affine.SectionsOnAffineOpens
import StacksFrontier.AlgebraicGeometry.Descent.QuasiAffineFlatBaseChange

/-! # Constant global functions after base change to an affine chart -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

theorem bijective_app_of_isPullback_of_bijective_of_isAffineOpen
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fY] [IsSeparated fY]
    (hY : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fY.appTop).hom)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Bijective (p₁.app U).hom := by
  apply bijective_app_of_bijective_appTop_morphismRestrict
  have : IsAffine U.toScheme := hU
  have : Subsingleton ↥(Spec (.of k)) := (inferInstance : Subsingleton (PrimeSpectrum k))
  have : IsIntegral (Spec (.of k)) := inferInstance
  have : Flat (U.ι ≫ fX) := inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace fY
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated fY
  have constant : IsIso ((ΓSpecIso (.of k)).inv ≫ fY.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hY
  have : IsIso fY.appTop := IsIso.of_isIso_comp_left (ΓSpecIso (.of k)).inv _
  have square := (isPullback_morphismRestrict p₁ U).flip.paste_horiz hP.flip
  have : IsIso (p₁ ∣_ U).appTop := (isPushout_appTop_of_flat square).isIso_inr_of_isIso
  exact ConcreteCategory.bijective_of_isIso _

end AlgebraicGeometry.Scheme.Hom
