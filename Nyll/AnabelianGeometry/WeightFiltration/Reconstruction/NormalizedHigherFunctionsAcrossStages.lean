/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.HigherFromNormalizedLow
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedLowChartTwoStageFunctions

/-! # Higher normalized functions on the literal lower charts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf

namespace AnabelianGeometry.WeightFiltration

/-- Transport the higher normalized functions at the intermediate coefficient
ring and their actual scalar bases to the original low chart. The two scalar
maps carry the same functions and the higher geometric coefficients retain
linear independence in the direct chart. -/
theorem exists_normalizedHigherFunctions_acrossStages
    {T S R : Type} [CommRing T] [CommRing S] [CommRing R]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n m q : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    let bS := specMap T S
    let bR := specMap T R
    let dR := specMap S R
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cIR := pullback.snd cS dR
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let lowS := (markedPoleIdeal (S := S) c s hs n).supportComplement
    let lowR := (markedPoleIdeal (S := R) c s hs n).supportComplement
    let highR := markedPoleIdeal (S := R) cS sS hsS m
    let _ : Module R Γ(highR.invModule, ⊤) := moduleSectionsOfHom cIR highR.invModule ⊤
    ∀ (gR : pullback c bR ⟶ pullback c bS) (hCartR : IsPullback gR cR cS dR)
      (_hOpenR : lowR = gR ⁻¹ᵁ lowS) (hInvR : highR.IsInvertible)
      (basisR : Module.Basis (Fin q) R Γ(highR.invModule, ⊤)),
    let uR (j : Fin q) := markedPoleSectionFunction highR hInvR (basisR j)
    ∃ (hIR : hCartR.isoPullback.hom ⁻¹ᵁ highR.supportComplement = lowR),
      let aR (j : Fin q) := hCartR.isoPullback.hom.appLE _ _ hIR.ge (uR j)
      ∀ (Q : Type) [Field Q] [Algebra T Q] [Algebra S Q] [Algebra R Q]
        [IsScalarTower T S Q] [IsScalarTower S R Q],
      let bQ := specMap T Q
      let dQ := specMap S Q
      let cQ := pullback.snd c bQ
      let cIQ := pullback.snd cS dQ
      let lowQ := (markedPoleIdeal (S := Q) c s hs n).supportComplement
      let highQ := markedPoleIdeal (S := Q) cS sS hsS m
      let _ : Module Q Γ(highQ.invModule, ⊤) := moduleSectionsOfHom cIQ highQ.invModule ⊤
      let _ : Algebra Q Γ(pullback cS dQ, highQ.supportComplement) :=
        algebraOfHom cIQ highQ.supportComplement
      let _ : Algebra Q Γ(pullback c bQ, lowQ) := algebraOfHom cQ lowQ
      ∀ (gQ : pullback c bQ ⟶ pullback c bS) (hCartQ : IsPullback gQ cQ cS dQ)
        (_hOpenQ : lowQ = gQ ⁻¹ᵁ lowS) (_hNonempty : Nonempty lowQ)
        (φ : pullback c bQ ⟶ pullback c bR) (η : pullback cS dQ ⟶ pullback cS dR)
        (_hφ : φ ≫ gR = gQ) (_hφBase : φ ≫ cR = cQ ≫ specMap R Q)
        (_hη : η ≫ pullback.fst cS dR = pullback.fst cS dQ)
        (_hηBase : η ≫ cIR = cIQ ≫ specMap R Q)
        (hLower : lowQ ≤ φ ⁻¹ᵁ lowR)
        (hHigher : highQ.supportComplement ≤ η ⁻¹ᵁ highR.supportComplement)
        (hInvQ : highQ.IsInvertible) (basisQ : Module.Basis (Fin q) Q Γ(highQ.invModule, ⊤)),
      let uQ (j : Fin q) := markedPoleSectionFunction highQ hInvQ (basisQ j)
      (∀ j, uQ j = η.appLE _ _ hHigher (uR j)) →
      ∃ (hIQ : hCartQ.isoPullback.hom ⁻¹ᵁ highQ.supportComplement = lowQ)
        (eQ : Γ(pullback cS dQ, highQ.supportComplement) ≃ₐ[Q] Γ(pullback c bQ, lowQ)),
        (∀ z, eQ z = hCartQ.isoPullback.hom.appLE _ _ hIQ.ge z) ∧
        (∀ j, eQ (uQ j) = φ.appLE _ _ hLower (aR j)) ∧
        LinearIndependent Q (fun j => φ.appLE _ _ hLower (aR j)) := by
  intro bS bR dR cS cR cIR sS hsS lowS lowR highR modR gR hCartR hOpenR hInvR basisR uR
  obtain ⟨hIR, _, _⟩ := exists_iteratedHigherToLowChartAlgEquiv
    c s hs n m hn hm gR hCartR hOpenR
  refine ⟨hIR, ?_⟩
  intro aR Q fieldQ algTQ algSQ algRQ towerTSQ towerSRQ bQ dQ cQ cIQ lowQ highQ modQ algIQ algQ
    gQ hCartQ hOpenQ hNonempty φ η hφ hφBase hη hηBase hLower hHigher hInvQ basisQ uQ hFunctions
  obtain ⟨hIQ, eQ, heQ⟩ := exists_iteratedHigherToLowChartAlgEquiv
    c s hs n m hn hm gQ hCartQ hOpenQ
  have hComm := iteratedHigherComparison_coherent cS dR dQ (specMap R Q)
    gR gQ cR cQ hCartR hCartQ φ hφ hφBase η hη hηBase
  have hBasis (j : Fin q) : eQ (uQ j) = φ.appLE lowR lowQ hLower (aR j) := by
    rw [heQ, hFunctions]
    exact higherOnLow_appLE_comp _ _ η φ hComm _ _ lowR lowQ
      hHigher hLower hIR.ge hIQ.ge (uR j)
  let : IsProper cS := inferInstanceAs (IsProper (pullback.snd c bS))
  let : SmoothOfRelativeDimension 1 cS :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bS))
  let : GeometricallyIntegral cS := inferInstanceAs (GeometricallyIntegral (pullback.snd c bS))
  let : IsIntegral (pullback cS dQ : Scheme) :=
    SmoothProperCurve.isIntegral_pullback_Spec_field dQ
  let : IsProper cIQ := inferInstanceAs (IsProper (pullback.snd cS dQ))
  let : SmoothOfRelativeDimension 1 cIQ :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd cS dQ))
  let sIQ := markedSectionAfterBaseChange (S := Q) cS sS hsS
  have hsIQ : sIQ ≫ cIQ = 𝟙 _ := pullback.lift_snd _ _ _
  let : Nonempty highQ.supportComplement := by
    obtain ⟨x⟩ := hNonempty
    refine ⟨⟨hCartQ.isoPullback.hom x.val, ?_⟩⟩
    change x.val ∈ hCartQ.isoPullback.hom ⁻¹ᵁ highQ.supportComplement
    rw [hIQ]
    exact x.property
  have hLI := linearIndependent_markedDeltaTransportedHigherBasis
    cIQ sIQ hsIQ m hm highQ rfl hInvQ basisQ eQ
  have hEq : (fun j => eQ (uQ j)) = fun j => φ.appLE lowR lowQ hLower (aR j) := funext hBasis
  exact ⟨hIQ, eQ, heQ, hBasis, hEq ▸ hLI⟩

end AnabelianGeometry.WeightFiltration
