/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Detecting bijections of section rings on affine opens -/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- The section map on an open agrees with the global section map of the restriction up to
the canonical isomorphisms of the section rings. -/
theorem bijective_app_of_bijective_appTop_morphismRestrict {X B : Scheme.{u}}
    (p : X ⟶ B) (U : B.Opens) (h : Function.Bijective (p ∣_ U).appTop) :
    Function.Bijective (p.app U) := by
  have hCompare := MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms CommRingCat.{u})
    (arrowResLEAppIso p U (p ⁻¹ᵁ U) le_rfl)
  change IsIso (p.resLE U (p ⁻¹ᵁ U) le_rfl).appTop ↔
    IsIso (p.appLE U (p ⁻¹ᵁ U) le_rfl) at hCompare
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at hCompare
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (hCompare.mp ((ConcreteCategory.isIso_iff_bijective _).mpr h))

/-- If pullback on sections is bijective on affine opens, it is bijective on every open. -/
theorem bijective_app_of_forall_isAffineOpen {X B : Scheme.{u}} (p : X ⟶ B)
    (h : ∀ U : B.Opens, IsAffineOpen U → Function.Bijective (p.app U)) (U : B.Opens) :
    Function.Bijective (p.app U) := by
  let F := B.sheaf
  let G := (TopCat.Sheaf.pushforward _ p.base).obj X.sheaf
  let φ : F ⟶ G := ⟨p.c⟩
  have hB : Opens.IsBasis (Set.range (Subtype.val : B.affineOpens → B.Opens)) := by
    rw [Subtype.range_coe]
    exact B.isBasis_affineOpens
  have hφ : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis hB (φ := φ) fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (h V.val V.property)
  have : IsIso (φ.hom.app (op U)) := ((sheafSections _ _).obj (op U)).map_isIso φ
  exact ConcreteCategory.bijective_of_isIso (φ.hom.app (op U))

end AlgebraicGeometry
