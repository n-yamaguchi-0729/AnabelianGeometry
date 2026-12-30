/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteSpecializationNaturality

/-! # Proper finite étale covers after strict henselian local base change -/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- A local map between henselian local rings with separably closed residue
fields induces an equivalence on finite étale covers of a proper family. -/
theorem pullback_isEquivalence_of_strictHenselianLocalBaseChange
    {A R : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (φ : A →+* R) [IsLocalHom φ] {Y X : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) [IsProper g] (f : X ⟶ Spec (.of R)) (a : X ⟶ Y)
    (ha : IsPullback a f g (Spec.map (CommRingCat.ofHom φ))) :
    (pullback a).IsEquivalence := by
  let r := pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let s := pullback.fst g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))
  let b := properClosedFiberMapOfLocalHom R f φ g a ha.w
  let : IsProper f := MorphismProperty.of_isPullback (P := @IsProper) ha inferInstance
  let : (pullback r).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_henselianLocalRing f
  let : (pullback s).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_henselianLocalRing g
  let : (pullback b).IsEquivalence :=
    pullback_properClosedFiberMapOfLocalHom_isEquivalence R f φ g a ha.w ha
  have heq : b ≫ s = r ≫ a := properClosedFiberMapOfLocalHom_fst R f φ g a ha.w
  let c : pullback (r ≫ a) ≅ pullback a ⋙ pullback r :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) r a _ rfl
  let d : pullback (r ≫ a) ≅ pullback s ⋙ pullback b :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) b s _ heq.symm
  let : (pullback a ⋙ pullback r).IsEquivalence :=
    Functor.isEquivalence_of_iso (c.symm ≪≫ d).symm
  exact Functor.isEquivalence_of_comp_right (pullback a) (pullback r)

end AlgebraicGeometry.FiniteEtale
