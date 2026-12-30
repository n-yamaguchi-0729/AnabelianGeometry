/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.CommonNormalizedLowCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleFunctionsCommonTower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleSectionEvaluationTower

/-! # The normalized pole presentation through an intermediate coefficient stage -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open AlgebraicGeometry.RelPicard.LFP.StageTransport

namespace AnabelianGeometry.WeightFiltration

/-- Mapping the relation list through a two-step scalar extension has the same image. -/
theorem markedDeltaCoefficientRelations_image_tower
    {T R Q I : Type} [CommRing T] [CommRing R] [CommRing Q]
    [Algebra T R] [Algebra T Q] [Algebra R Q] [IsScalarTower T R Q]
    (r : Finset (MvPolynomial I T)) :
    MvPolynomial.map (algebraMap R Q) ''
        (↑(markedDeltaCoefficientRelations (S := R) r) : Set (MvPolynomial I R)) =
      MvPolynomial.map (algebraMap T Q) '' (↑r : Set (MvPolynomial I T)) := by
  rw [markedDeltaCoefficientRelations, @Finset.coe_image _ _ (Classical.decEq _), Set.image_image]
  apply Set.image_congr' rfl
  intro z
  rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq T R Q]

/-- A normalized low chart retains its rank and every scalar presentation at
any intermediate coefficient ring. Its new finite relation list is the
image of the original relations. -/
theorem exists_normalizedLowChart_at_intermediateRing
    {T S R : Type} [CommRing T] [CommRing S] [CommRing R]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ)
    (low : NormalizedLowChart (S := S) c s hs n) :
    let XS := pullback c (specMap T S)
    let XR := pullback c (specMap T R)
    let cR := pullback.snd c (specMap T R)
    let HS := markedPoleIdeal (S := S) c s hs n
    let HR := markedPoleIdeal (S := R) c s hs n
    ∃ (new : NormalizedLowChart (S := R) c s hs n),
      ∃ (_hrank : new.rank = low.rank),
      HEq new.relations (markedDeltaCoefficientRelations (S := R) low.relations) ∧
      ∃ (φ : XR ⟶ XS) (_ : IsPullback φ cR (pullback.snd c (specMap T S)) (specMap S R))
        (_ : φ ≫ pullback.fst c (specMap T S) = pullback.fst c (specMap T R))
        (hOpen : HR.supportComplement = φ ⁻¹ᵁ HS.supportComplement),
        HEq (fun i => markedPoleSectionFunction HR new.invertible (new.basis i))
          (fun i => φ.appLE HS.supportComplement HR.supportComplement hOpen.le
            (markedPoleSectionFunction HS low.invertible (low.basis i))) := by
  intro XS XR cR HS HR
  obtain ⟨gR, hCartR, hProjR, hOpenR, hHR, basisR, hGenR, hSurjR, hKerR⟩ := low.specialise R
  let rR := markedDeltaCoefficientRelations (S := R) low.relations
  let aR (i : Fin low.rank) := markedPoleSectionFunction HR hHR (basisR i)
  have hRelations : (↑rR : Set (MvPolynomial (Fin low.rank) R)) =
      MvPolynomial.map (algebraMap S R) '' (↑low.relations : Set _) :=
    @Finset.coe_image _ _ (Classical.decEq _) _ _
  let newer : NormalizedLowChart (S := R) c s hs n := {
    rank := low.rank
    invertible := hHR
    basis := basisR
    relations := rR
    presentation := ⟨hSurjR, hKerR.trans (congrArg Ideal.span hRelations).symm⟩
    specialise := by
      intro Q ringQ algTQ algRQ towerTRQ bR bQ XR' XQ cQ HR' HQ UR UQ modQ algQ
      let : Algebra S Q := ((algebraMap R Q).comp (algebraMap S R)).toAlgebra
      let : IsScalarTower S R Q := IsScalarTower.of_algebraMap_eq' rfl
      let : IsScalarTower T S Q := IsScalarTower.of_algebraMap_eq fun t => by
        rw [IsScalarTower.algebraMap_apply T R Q, IsScalarTower.algebraMap_apply T S R]
        rfl
      obtain ⟨gQ, hCartQ, hProjQ, hOpenQ, hHQ, basisQ, hGenQ, hSurjQ, hKerQ⟩ := low.specialise Q
      obtain ⟨φ, hCart, hProj, hOpen, hFunctions⟩ := markedPoleFunctions_appLE_commonTower
        (R := T) (A := S) (S := R) (Q := Q) c s hs n
        gR gQ hProjR hProjQ hCartR.w hCartQ.w hOpenR hOpenQ
      refine ⟨φ, hCart, hProj, hOpen, hHQ, basisQ, fun i => ?_, hSurjQ, ?_⟩
      · exact (hGenQ i).trans ((hFunctions _).symm.trans
          (congrArg (fun z => φ.appLE UR UQ hOpen.le z) (hGenR i).symm))
      · rw [markedDeltaCoefficientRelations_image_tower low.relations]
        exact hKerQ
  }
  refine ⟨newer, rfl, HEq.rfl, gR, hCartR, hProjR, hOpenR, heq_of_eq ?_⟩
  exact funext hGenR

/-- The scalar maps on the three direct extensions compose by their actual
curve and coefficient projections. -/
theorem directScalarTransition_comp
    {T S R Q : Type} [CommRing T] [CommRing S] [CommRing R] [CommRing Q]
    [Algebra T S] [Algebra T R] [Algebra T Q] [Algebra S R] [Algebra S Q] [Algebra R Q]
    [IsScalarTower S R Q] {X : Scheme} (c : X ⟶ Spec (.of T)) :
    let bS := specMap T S
    let bR := specMap T R
    let bQ := specMap T Q
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cQ := pullback.snd c bQ
    ∀ (gR : pullback c bR ⟶ pullback c bS) (gQ : pullback c bQ ⟶ pullback c bS)
      (g : pullback c bQ ⟶ pullback c bR),
      gR ≫ pullback.fst c bS = pullback.fst c bR →
      gQ ≫ pullback.fst c bS = pullback.fst c bQ →
      g ≫ pullback.fst c bR = pullback.fst c bQ →
      gR ≫ cS = cR ≫ specMap S R → gQ ≫ cS = cQ ≫ specMap S Q →
      g ≫ cR = cQ ≫ specMap R Q → g ≫ gR = gQ := by
  intro bS bR bQ cS cR cQ gR gQ g hR hQ hg hgR hgQ hbase
  apply pullback.hom_ext
  · rw [Category.assoc, hR, hg, hQ]
  · change (g ≫ gR) ≫ cS = gQ ≫ cS
    rw [Category.assoc, hgR, ← Category.assoc, hbase, Category.assoc,
      Algebra.Descent.specMap_tower S R Q, hgQ]

/-- At every retained marked section, the actual pullback on the generator
chart preserves evaluation through the prescribed scalar map. -/
theorem normalizedChart_scalarEvaluations
    {T R Q M : Type} [CommRing T] [CommRing R] [CommRing Q]
    [Algebra T R] [Algebra T Q] [Algebra R Q] [IsScalarTower T R Q]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : M → (Spec (.of T) ⟶ X)) (hs : ∀ m, s m ≫ c = 𝟙 _)
    (m : M) (n : ℕ) (hn : n ≠ 0)
    (hDisj : ∀ j, j ≠ m → Disjoint (Set.range (s j)) (Set.range (s m))) :
    let bR := specMap T R
    let bQ := specMap T Q
    let XR := pullback c bR
    let XQ := pullback c bQ
    let cR := pullback.snd c bR
    let cQ := pullback.snd c bQ
    let UR := (markedPoleIdeal (S := R) c (s m) (hs m) n).supportComplement
    let UQ := (markedPoleIdeal (S := Q) c (s m) (hs m) n).supportComplement
    let sR (j : M) := markedSectionAfterBaseChange (S := R) c (s j) (hs j)
    let sQ (j : M) := markedSectionAfterBaseChange (S := Q) c (s j) (hs j)
    let hsR (j : M) : sR j ≫ cR = 𝟙 _ := pullback.lift_snd _ _ _
    let hsQ (j : M) : sQ j ≫ cQ = 𝟙 _ := pullback.lift_snd _ _ _
    let hR : ∀ j : {j : M // j ≠ m}, ⊤ ≤ sR j.val ⁻¹ᵁ UR := fun j =>
      markedSectionAfterBaseChange_lies_in_poleComplement (S := R) c
        (s m) (s j.val) (hs m) (hs j.val) (hDisj j.val j.property) n hn
    let hQ : ∀ j : {j : M // j ≠ m}, ⊤ ≤ sQ j.val ⁻¹ᵁ UQ := fun j =>
      markedSectionAfterBaseChange_lies_in_poleComplement (S := Q) c
        (s m) (s j.val) (hs m) (hs j.val) (hDisj j.val j.property) n hn
    ∀ (φ : XQ ⟶ XR) (_hProj : φ ≫ pullback.fst c bR = pullback.fst c bQ)
      (hBase : φ ≫ cR = cQ ≫ specMap R Q) (hOpen : UQ ≤ φ ⁻¹ᵁ UR)
      (j : {j : M // j ≠ m}) (z : Γ(XR, UR)),
      affineMarkedSectionEvaluation cQ (sQ j.val) (hsQ j.val) UQ (hQ j)
          (affineChartPullbackAlgHom cR cQ φ hBase UR UQ hOpen z) =
        algebraMap R Q (affineMarkedSectionEvaluation cR (sR j.val) (hsR j.val) UR (hR j) z) := by
  intro bR bQ XR XQ cR cQ UR UQ sR sQ hsR hsQ hR hQ φ hProj hBase hOpen j z
  exact affineMarkedSectionEvaluation_on_markedPoleTower c (s j.val) (hs j.val) φ
    hProj hBase UR UQ hOpen (hR j) (hQ j) z

end AnabelianGeometry.WeightFiltration
