/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AbelianSheafFunctors
public import Nyll.EtaleCohomology.Classical.CoefficientSheaves
public import Nyll.EtaleCohomology.Sites.SheafFunctors
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Whiskering
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.MainstreamTransport

/-!
# Forgetting coefficients under actual étale inverse image

The right adjoint of forgetting coefficients acts pointwise on sheaves and
commutes with direct image. Uniqueness of left adjoints therefore identifies
module inverse image followed by forgetting with abelian inverse image.
The pointwise coefficient adjunction also proves compatibility with the
actual inverse-image/direct-image units.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]

/-- Actual module inverse image commutes with forgetting the coefficient action. -/
def etalePullbackForgetCoefficientsIso :
    etalePullback f R ⋙
        Classical.forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) ≅
      Classical.forgetCoefficients.{u + 1, u, u, u} (J := Y.smallEtaleTopology) ⋙
        etaleAbelianPullback f :=
  let adj := Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  ((etalePullbackPushforwardAdjunction f R).comp
    (SmallEtale.sheafComposeAdjunction X.smallEtaleTopology adj)).leftAdjointUniq
      ((SmallEtale.sheafComposeAdjunction Y.smallEtaleTopology adj).comp
        (etaleAbelianPullbackPushforwardAdjunction f))

/-- The coefficient comparison carries the forgotten actual module unit to
the actual abelian unit. -/
theorem etalePullbackForgetCoefficientsIso_unit
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} R)) :
    (Classical.forgetCoefficients.{u + 1, u, u, u} (J := Y.smallEtaleTopology)).map
        ((etalePullbackPushforwardAdjunction f R).unit.app F) ≫
      (etaleAbelianPushforward f).map
        ((etalePullbackForgetCoefficientsIso f R).hom.app F) =
    (etaleAbelianPullbackPushforwardAdjunction f).unit.app
      (Classical.forgetCoefficients.{u + 1, u, u, u}.obj F) := by
  let adj := Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  let adjX := SmallEtale.sheafComposeAdjunction X.smallEtaleTopology adj
  let adjY := SmallEtale.sheafComposeAdjunction Y.smallEtaleTopology adj
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((etalePullbackPushforwardAdjunction f R).comp adjX)
    (adjY.comp (etaleAbelianPullbackPushforwardAdjunction f)) F
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  have hn :
      (etalePullbackPushforwardAdjunction f R).unit.app F ≫
          (etalePushforward f R).map (adjX.unit.app ((etalePullback f R).obj F)) =
        adjY.unit.app F ≫
          (sheafCompose Y.smallEtaleTopology
            (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).rightAdjoint).map
            ((Classical.forgetCoefficients.{u + 1, u, u, u}
              (J := Y.smallEtaleTopology)).map
                ((etalePullbackPushforwardAdjunction f R).unit.app F)) :=
    adjY.unit.naturality ((etalePullbackPushforwardAdjunction f R).unit.app F)
  apply (adjY.homEquiv F _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  erw [Functor.map_comp]
  rw [← Category.assoc, ← hn]
  exact h

end EtaleCohomology
