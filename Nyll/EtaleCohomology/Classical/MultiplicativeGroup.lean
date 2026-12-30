/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Descent.FppfGmRepresentable
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.RepresentableSheaves
public import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.Torsor
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# The actual multiplicative group on the small étale site

We restrict the existing fppf sheaf of units from the algebraic-curve
library. Its descent proof is reused unchanged. Sections are the actual
units of the actual scheme's global section ring, with ordinary pullback.

The power morphism below will be used in the étale Kummer sequence.
This file does not assert its epimorphy or any higher cohomology vanishing.
-/

@[expose] public section

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

/-- The small étale sheaf of units, restricted from the fppf sheaf. -/
def etaleMultiplicativeGroupSheaf (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} := by
  have : (Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X).IsContinuous
      X.smallEtaleTopology Scheme.etaleTopology :=
    Functor.isContinuous_comp _ _ _ (Scheme.etaleTopology.over X) _
  let G := FppfRepresentableGroupSchemeSheaf.GmAbelianSheaf.{u}
  exact ((Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X).sheafPushforwardContinuous
    AddCommGrpCat.{u} X.smallEtaleTopology Scheme.etaleTopology).obj
      ⟨G.obj, Presheaf.IsSheaf.of_le etaleTopology_le_fppfTopology G.property⟩

/-- Sections are actual units, with their multiplicative law written additively. -/
def etaleMultiplicativeGroupSectionsEquiv (X : Scheme.{u}) (V : X.Etale) :
    (etaleMultiplicativeGroupSheaf X).obj.obj (op V) ≃+
      Additive ((Γ(V.left, ⊤) : Type u)ˣ) :=
  AddEquiv.refl _

/-- Multiplication by n on this abelian sheaf is the usual nth-power map on units. -/
def etaleMultiplicativeGroupPower (X : Scheme.{u}) (n : ℕ) :
    etaleMultiplicativeGroupSheaf X ⟶ etaleMultiplicativeGroupSheaf X :=
  n • 𝟙 _

/-- On an actual affine étale object, Gm sections are the units of the
original ring, via the canonical Gamma-Spec isomorphism. -/
def etaleMultiplicativeGroupSpecSectionsEquiv (X : Scheme.{u})
    (R : CommRingCat.{u}) (f : Spec R ⟶ X) [Etale f] :
    (etaleMultiplicativeGroupSheaf X).obj.obj (op (Scheme.Etale.mk f)) ≃+
      Additive Rˣ :=
  (etaleMultiplicativeGroupSectionsEquiv X (Scheme.Etale.mk f)).trans
    (Units.mapEquiv (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

end EtaleCohomology
