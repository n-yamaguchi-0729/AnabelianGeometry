/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Constructible.FiniteEtaleSheaf
public import Nyll.EtaleCohomology.Constructible.FiniteLocallyConstantSet
public import Nyll.EtaleCohomology.Constructible.Representability
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Finite étale schemes and finite locally constant sheaves

The represented-sheaf functor gives an equivalence from finite étale schemes
over an arbitrary scheme to the full subcategory of finite locally constant
sheaves on its small étale site. Full faithfulness is the existing Yoneda
comparison. Essential surjectivity uses the actual finite étale representer
constructed by affine effective descent and Zariski gluing.

No finiteness, connectedness, separation, or field hypothesis is imposed on
the base. The inverse functor and its unit and counit come from the proved
full faithfulness and essential surjectivity, without new global instances.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace EtaleCohomology

/-- The full subcategory of finite locally constant set sheaves on the small étale site. -/
abbrev EtaleFiniteLocallyConstantSetSheaf (X : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsEtaleFiniteLocallyConstantSet (X := X))

/-- Finite étale schemes are equivalent to finite locally constant étale set sheaves. -/
def finiteEtaleEquivFiniteLocallyConstantSetSheaf (X : Scheme.{u}) :
    FiniteEtale X ≌ EtaleFiniteLocallyConstantSetSheaf X := by
  let F : FiniteEtale X ⥤ EtaleFiniteLocallyConstantSetSheaf X :=
    ObjectProperty.lift (IsEtaleFiniteLocallyConstantSet (X := X))
      (finiteEtaleSheaf X) finiteEtaleSheaf_isEtaleFiniteLocallyConstantSet
  letI : F.IsEquivalence :=
    { faithful := inferInstance
      full := inferInstance
      essSurj := ⟨fun G => by
        obtain ⟨Z, ⟨e⟩⟩ := G.property.exists_finiteEtaleSheaf_iso
        exact ⟨Z, ⟨ObjectProperty.isoMk (IsEtaleFiniteLocallyConstantSet (X := X)) e⟩⟩⟩ }
  exact F.asEquivalence

end EtaleCohomology
