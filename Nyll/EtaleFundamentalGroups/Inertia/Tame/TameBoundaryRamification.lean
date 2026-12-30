/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.OriginalTameRamification
public import Nyll.EtaleFundamentalGroups.Tame.FiniteTame
public import Mathlib.Algebra.CharP.Algebra

/-!
# Original boundary indices of an actual tame cover

The defining finite-tame monodromy condition supplies prime-to-characteristic ramification
at every maximal prime of the original boundary normalization. No classical tameness or
ramification-index condition is an input.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Tame

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory SchemeTheory
open CategoryTheory.PreGaloisCategory TopologicalSpace

universe u

local instance openDominant {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- At a boundary point of a tame cover, every wild inertia group above the point
fixes the original generic fibre. -/
theorem normalizationWild_fixed_of_isTame
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) (htame : IsTame c j W)
    (x : X) (hx : IsClosed ({x} : Set X)) (hboundary : x ∉ Set.range j) :
    let A := X.presheaf.stalk x
    let _ : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
    let _ : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (L := U.functionField) (U.fromSpecStalk (genericPoint U) ≫ j) x
    let _ : IsFractionRing A U.functionField :=
      genericFieldSourceStalk_isFractionRing (L := U.functionField)
        (U.fromSpecStalk (genericPoint U) ≫ j) x
    let Ω := SeparableClosure U.functionField
    let _ : Algebra A Ω := ((algebraMap U.functionField Ω).comp
      (algebraMap A U.functionField)).toAlgebra
    let _ : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal],
      ∀ σ : (Inertia.actualNormalizationWildGroup A U.functionField Ω Q).carrier,
        ∀ a : (fiber (U.genericExtensionMorphism Ω)).obj W,
          (fieldSourceAbsoluteGaloisHom U.functionField Ω
            (U.fromSpecStalk (genericPoint U)) σ.val.val).asIso.hom.app W a = a := by
  intro A hD alg frac Ω algΩ tower Q hQ σ a
  refine (isTame_iff c j W).mp htame x hx hboundary
    (fieldSourceAbsoluteGaloisHom U.functionField Ω
      (U.fromSpecStalk (genericPoint U)) σ.val.val) ?_ a
  exact (le_iSup (fun R : MaximalSpectrum (normalizationCommAlgCat A Ω) =>
    let : R.asIdeal.IsMaximal := R.isMaximal
    (Inertia.actualNormalizationWildSubgroup A U.functionField Ω R.asIdeal).map
      ((fieldSourceAbsoluteGaloisHom U.functionField Ω
        (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
        (Inertia.actualNormalizationInertiaInclusion A U.functionField Ω R.asIdeal).hom'))
    ⟨Q, hQ⟩) ⟨σ.val, σ.property, rfl⟩

/-- At a closed boundary point, an actual tame Galois cover has prime-to-`p`
indices on its original function-field normalization in characteristic `p`. -/
theorem original_boundary_ramification_coprime_of_isTame
    {k : Type u} [Field k] {X U : Scheme.{u}}
    [IsIntegral X] [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) [IsGalois W] (htame : IsTame c j W)
    (x : X) (hx : IsClosed ({x} : Set X)) (hboundary : x ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    let _ : IsDominant j :=
      ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
    let _ : IsDominant (U.fromSpecStalk (genericPoint U)) :=
      AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
    let A := X.presheaf.stalk x
    let _ : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (L := U.functionField) (U.fromSpecStalk (genericPoint U) ≫ j) x
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let _ : Algebra A W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap A U.functionField)).toAlgebra
    ∀ (q : Ideal (integralClosure A W.left.functionField)) [q.IsMaximal],
      p.Coprime (q.ramificationIdx A) := by
  intro domJ domSource A alg hIntegral algW algAW q hq
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  have : IsFractionRing A U.functionField :=
    genericFieldSourceStalk_isFractionRing (L := U.functionField)
      (U.fromSpecStalk (genericPoint U) ≫ j) x
  let Ω := SeparableClosure U.functionField
  let : Algebra A Ω := ((algebraMap U.functionField Ω).comp
    (algebraMap A U.functionField)).toAlgebra
  have : IsScalarTower A U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A U.functionField W.left.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k A := NeronModelInfra.stalkAlgebra c x
  have : CharP (IsLocalRing.ResidueField A) p :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue A).comp (algebraMap k A)).injective p
  exact Inertia.finiteGaloisCover_original_ramification_coprime_of_wild_fixed A Ω W p
    (normalizationWild_fixed_of_isTame c j W htame x hx hboundary) q

end EtaleFundamentalGroups.Tame
