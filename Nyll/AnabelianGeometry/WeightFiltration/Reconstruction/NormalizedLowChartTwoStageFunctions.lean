/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedLowChartIntermediateStage

/-! # The original low generators on the two simultaneous scalar charts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open AlgebraicGeometry.RelPicard.LFP.StageTransport

namespace AnabelianGeometry.WeightFiltration

/-- The two scalar changes of the original low chart give the same normalized
functions after passage through an intermediate stage. The rank stays fixed
and the conclusion retains both specified Cartesian maps to the low chart. -/
theorem exists_normalizedLowChart_twoStageFunctions
    {T S R : Type} [CommRing T] [CommRing S] [CommRing R]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n : ℕ)
    (low : NormalizedLowChart (S := S) c s hs n) :
    let bS := specMap T S
    let bR := specMap T R
    let XS := pullback c bS
    let XR := pullback c bR
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let HS := markedPoleIdeal (S := S) c s hs n
    let HR := markedPoleIdeal (S := R) c s hs n
    let US := HS.supportComplement
    let UR := HR.supportComplement
    let aS (i : Fin low.rank) := markedPoleSectionFunction HS low.invertible (low.basis i)
    let rR := markedDeltaCoefficientRelations (S := R) low.relations
    ∃ (gR : XR ⟶ XS) (_hCartR : IsPullback gR cR cS (specMap S R))
      (_hProjR : gR ≫ pullback.fst c bS = pullback.fst c bR)
      (hOpenR : UR = gR ⁻¹ᵁ US),
      let aR := fun i => gR.appLE US UR hOpenR.le (aS i)
      let _ : Algebra R Γ(XR, UR) := algebraOfHom cR UR
      let fR : MvPolynomial (Fin low.rank) R →ₐ[R] Γ(XR, UR) := aeval aR
      Function.Surjective fR ∧ RingHom.ker fR.toRingHom = Ideal.span (↑rR : Set _) ∧
      ∀ (Q : Type) [CommRing Q] [Algebra T Q] [Algebra R Q] [IsScalarTower T R Q],
        let _ : Algebra S Q := ((algebraMap R Q).comp (algebraMap S R)).toAlgebra
        let bQ := specMap T Q
        let XQ := pullback c bQ
        let cQ := pullback.snd c bQ
        let HQ := markedPoleIdeal (S := Q) c s hs n
        let UQ := HQ.supportComplement
        let _ : Module Q Γ(HQ.invModule, ⊤) := moduleSectionsOfHom cQ HQ.invModule ⊤
        let _ : Algebra Q Γ(XQ, UQ) := algebraOfHom cQ UQ
        ∃ (gQ : XQ ⟶ XS) (_hCartQ : IsPullback gQ cQ cS (specMap S Q))
          (_hProjQ : gQ ≫ pullback.fst c bS = pullback.fst c bQ)
          (hOpenQ : UQ = gQ ⁻¹ᵁ US)
          (φ : XQ ⟶ XR) (_hCart : IsPullback φ cQ cR (specMap R Q))
          (_hProj : φ ≫ pullback.fst c bR = pullback.fst c bQ)
          (hOpen : UQ = φ ⁻¹ᵁ UR) (_hComp : φ ≫ gR = gQ)
          (hHQ : HQ.IsInvertible) (basisQ : Module.Basis (Fin low.rank) Q Γ(HQ.invModule, ⊤)),
          let aQ := fun i => markedPoleSectionFunction HQ hHQ (basisQ i)
          let fQ : MvPolynomial (Fin low.rank) Q →ₐ[Q] Γ(XQ, UQ) := aeval aQ
          (∀ i, aQ i = gQ.appLE US UQ hOpenQ.le (aS i)) ∧
          (∀ i, aQ i = φ.appLE UR UQ hOpen.le (aR i)) ∧
          Function.Surjective fQ ∧ RingHom.ker fQ.toRingHom =
            Ideal.span (MvPolynomial.map (algebraMap R Q) '' (↑rR : Set _)) := by
  intro bS bR XS XR cS cR HS HR US UR aS rR
  obtain ⟨gR, hCartR, hProjR, hOpenR, hHR, basisR, hGenR, hSurjR, hKerR⟩ := low.specialise R
  refine ⟨gR, hCartR, hProjR, hOpenR, ?_⟩
  intro aR algR fR
  have hFamilyR : aR = fun i => markedPoleSectionFunction HR hHR (basisR i) :=
    (funext hGenR).symm
  have hfR : fR = aeval (fun i => markedPoleSectionFunction HR hHR (basisR i)) := by
    change aeval aR = _
    rw [hFamilyR]
  refine ⟨hfR.symm ▸ hSurjR, ?_, ?_⟩
  · rw [hfR, hKerR]
    exact congrArg Ideal.span (@Finset.coe_image _ _ (Classical.decEq _) _ _).symm
  · intro Q ringQ algTQ algRQ towerTRQ algSQ bQ XQ cQ HQ UQ modQ algQ
    let : IsScalarTower S R Q := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower T S Q := IsScalarTower.of_algebraMap_eq fun t => by
      rw [IsScalarTower.algebraMap_apply T R Q, IsScalarTower.algebraMap_apply T S R]
      rfl
    obtain ⟨gQ, hCartQ, hProjQ, hOpenQ, hHQ, basisQ, hGenQ, hSurjQ, hKerQ⟩ := low.specialise Q
    obtain ⟨φ, hCart, hProj, hOpen, hFunctions⟩ := markedPoleFunctions_appLE_commonTower
      (R := T) (A := S) (S := R) (Q := Q) c s hs n
      gR gQ hProjR hProjQ hCartR.w hCartQ.w hOpenR hOpenQ
    have hComp := directScalarTransition_comp c gR gQ φ
      hProjR hProjQ hProj hCartR.w hCartQ.w hCart.w
    refine ⟨gQ, hCartQ, hProjQ, hOpenQ, φ, hCart, hProj, hOpen, hComp, hHQ, basisQ, ?_⟩
    intro aQ fQ
    exact ⟨hGenQ, fun j => (hGenQ j).trans (hFunctions (aS j)).symm, hSurjQ,
      hKerQ.trans
        (congrArg Ideal.span (markedDeltaCoefficientRelations_image_tower low.relations)).symm⟩

end AnabelianGeometry.WeightFiltration
