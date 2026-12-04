/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TameBoundaryRamification
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FiniteTame
public import Mathlib.Algebra.CharP.Algebra

/-!
# Original boundary etaleness of actual tame characteristic-primary covers

The original finite-tame monodromy supplies the exact local hypothesis of the proved native
p-group normalization criterion. Every literal original boundary-stalk normalization is
etale, with no ramification condition supplied by the caller. This is the local step for
extending actual characteristic-primary covers to the compactification.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Tame

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory SchemeTheory
open CategoryTheory.PreGaloisCategory TopologicalSpace

universe u

local instance primaryOpenDominant {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

/-- An actual tame Galois p-group cover in characteristic p extends etale
over every original closed boundary stalk, on its original function field. -/
theorem original_boundary_normalization_etale_of_isTame_isPGroup
    {k : Type u} [Field k] {X U : Scheme.{u}}
    [IsIntegral X] [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (W : FiniteEtale U) [IsGalois W] (htame : IsTame c j W)
    (x : X) (hx : IsClosed ({x} : Set X)) (hboundary : x ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hP : IsPGroup p (Aut W)) :
    let _ : IsDominant j :=
      ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
    let _ : IsDominant (U.fromSpecStalk (genericPoint U)) := genericSourceDominant U
    let A := X.presheaf.stalk x
    let _ : Algebra A U.functionField :=
      genericFieldSourceStalkAlgebra (L := U.functionField) (U.fromSpecStalk (genericPoint U) ≫ j) x
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let _ : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let _ : Algebra A W.left.functionField :=
      ((algebraMap U.functionField W.left.functionField).comp
        (algebraMap A U.functionField)).toAlgebra
    Algebra.Etale A (integralClosure A W.left.functionField) := by
  intro domJ domSource A alg hIntegral algW algAW
  have : IsDominant j :=
    ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  have : IsDominant (U.fromSpecStalk (genericPoint U)) := genericSourceDominant U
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
  apply Inertia.finiteGaloisCover_normalization_etale_of_wild_fixed_of_isPGroup A Ω W p hP
  intro Q hQ σ a
  have hmem :
      fieldSourceAbsoluteGaloisHom U.functionField Ω
        (U.fromSpecStalk (genericPoint U)) σ.val.val ∈
        normalizationWildImageAt k U.functionField Ω c j
          (U.fromSpecStalk (genericPoint U)) x hx := by
    change _ ∈ (⨆ R : MaximalSpectrum (normalizationCommAlgCat A Ω),
      let : R.asIdeal.IsMaximal := R.isMaximal
      (Inertia.actualNormalizationWildSubgroup A U.functionField Ω R.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom U.functionField Ω
          (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
          (Inertia.actualNormalizationInertiaInclusion A U.functionField Ω R.asIdeal).hom'))
    exact (le_iSup (fun R : MaximalSpectrum (normalizationCommAlgCat A Ω) =>
      let : R.asIdeal.IsMaximal := R.isMaximal
      (Inertia.actualNormalizationWildSubgroup A U.functionField Ω R.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom U.functionField Ω
          (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
          (Inertia.actualNormalizationInertiaInclusion A U.functionField Ω R.asIdeal).hom'))
      ⟨Q, hQ⟩) ⟨σ.val, σ.property, rfl⟩
  exact (isTame_iff c j W).mp htame x hx hboundary _ hmem a

end EtaleFundamentalGroups.Tame
