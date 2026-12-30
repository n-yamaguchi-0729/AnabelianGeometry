/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap

import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Base change of the original section ideal

The ideal of the rigidifying section is the inverse image of the original section ideal.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {C : Scheme.{u}}

/-- The ideal of the specified section commutes with its actual base-change map. -/
theorem RelPicard.sectionIdeal_comap (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) {T T' : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) :
    (RelPicard.sectionIdeal c ε t).comap (RelPicard.baseChangeSnd c ψ) =
      RelPicard.sectionIdeal c ε t' := by
  have section_comp {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) :
      RelPicard.rigSection c z ε ≫ pullback.snd c z = 𝟙 Z := pullback.lift_snd _ _ _
  have outer : IsPullback ψ.val (RelPicard.rigSection c t' ε ≫ pullback.snd c t')
      (RelPicard.rigSection c t ε ≫ pullback.snd c t) ψ.val := by
    rw [section_comp, section_comp]
    exact IsPullback.id_vert ψ.val
  have : IsClosedImmersion (RelPicard.rigSection c t ε) := by
    have : IsClosedImmersion (RelPicard.rigSection c t ε ≫ pullback.snd c t) := by
      rw [section_comp]
      infer_instance
    exact IsClosedImmersion.of_comp _ (pullback.snd c t)
  have sectionPullback := (IsPullback.of_bot outer
    (RelPicard.rigSection_baseChangeSnd c ε ψ).symm (RelPicard.isPullback_baseChangeSnd c ψ)).flip
  change (RelPicard.rigSection c t ε).ker.comap _ = (RelPicard.rigSection c t' ε).ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso sectionPullback.isoPullback.hom,
    sectionPullback.isoPullback_hom_fst]

end AlgebraicGeometry
