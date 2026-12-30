/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedScalarMarkingGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedDeltaActualGeometry

/-! # Geometric parameter charts from the actual scalar presentation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf
open AlgebraicCurve

namespace AnabelianGeometry.WeightFiltration

/-- Retained marked section evaluation at any scalar stage of the chart. -/
@[expose] def normalizedMarkedChartEvaluation
    {T R M : Type} [CommRing T] [CommRing R] [Algebra T R] {X : Scheme}
    (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (m : M → (Spec (.of T) ⟶ X)) (hm : ∀ a, m a ≫ c = 𝟙 _)
    (pole : M) (n : ℕ) (hn : n ≠ 0)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun a => m a z)) :
    let cR := pullback.snd c (specMap T R)
    let U := (markedPoleIdeal (S := R) c (m pole) (hm pole) n).supportComplement
    let _ : Algebra R Γ(pullback c (specMap T R), U) := algebraOfHom cR U
    {j // j ≠ pole} → Γ(pullback c (specMap T R), U) →ₐ[R] R := by
  intro cR U algR j
  let s := markedSectionAfterBaseChange (S := R) c (m j.val) (hm j.val)
  have hSection : s ≫ cR = 𝟙 _ := pullback.lift_snd _ _ _
  have hInside : ⊤ ≤ s ⁻¹ᵁ U :=
    markedSectionAfterBaseChange_lies_in_poleComplement c (m pole) (m j.val) (hm pole) (hm j.val)
      (originalMarkedSections_disjoint_ranges c m hm hDistinct j.val pole j.property) n hn
  exact affineMarkedSectionEvaluation cR s hSection U hInside

/-- A normalized scalar presentation supplies the actual geometric chart for
the parameter algebra, with the original low and higher functions and the
retained section evaluations. -/
def literalMarkedGeometricChart_from_scalarPresentation
    {T R L M I J : Type} [CommRing T] [CommRing R] [Field L] [IsAlgClosed L] [CharZero L]
    [Algebra T R] [Algebra T L] [Algebra R L] [IsScalarTower T R L] [Fintype M]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (marks : M → (Spec (.of T) ⟶ X))
    (hMarks : ∀ a, marks a ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun a => marks a z))
    (pole : M) (hHyper : 2 < markedPoleDegreeMinimum (L := L) c + Fintype.card M)
    (n : ℕ) (hn : n ≠ 0)
    (hAffine : IsAffineOpen (marks pole).ker.supportComplement) :
    let bR := specMap T R
    let bL := specMap T L
    let XR := pullback c bR
    let XL := pullback c bL
    let cR := pullback.snd c bR
    let cL := pullback.snd c bL
    let PR := markedPoleIdeal (S := R) c (marks pole) (hMarks pole) n
    let PL := markedPoleIdeal (S := L) c (marks pole) (hMarks pole) n
    let UR := PR.supportComplement
    let UL := PL.supportComplement
    let _ : Algebra R Γ(XR, UR) := algebraOfHom cR UR
    let _ : Algebra L Γ(XL, UL) := algebraOfHom cL UL
    let _ : Algebra R Γ(XL, UL) := ((algebraMap L Γ(XL, UL)).comp (algebraMap R L)).toAlgebra
    let _ : Module L Γ(PL.invModule, ⊤) := moduleSectionsOfHom cL PL.invModule ⊤
    let p := normalizedMarkedChartEvaluation (R := R) c marks hMarks pole n hn hDistinct
    ∀ (a : I → Γ(XR, UR)) (u : J → Γ(XR, UR)) (r : Finset (MvPolynomial I R))
      (φ : XL ⟶ XR) (_hProj : φ ≫ pullback.fst c bR = pullback.fst c bL)
      (hBase : φ ≫ cR = cL ≫ specMap R L) (hOpen : UL ≤ φ ⁻¹ᵁ UR)
      (hInv : PL.IsInvertible) (basis : Module.Basis I L Γ(PL.invModule, ⊤)),
    let pull := affineChartPullbackAlgHom cR cL φ hBase UR UL hOpen
    markedPoleDegreeMinimum (L := L) c ≤ n → Nonempty UL →
    (pull ∘ a = fun i => markedPoleSectionFunction PL hInv (basis i)) →
    LinearIndependent L (pull ∘ u) →
    Function.Surjective (aeval (pull ∘ a) : MvPolynomial I L →ₐ[L] Γ(XL, UL)) →
    RingHom.ker (aeval (pull ∘ a) : MvPolynomial I L →ₐ[L] Γ(XL, UL)).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R L) '' (↑r : Set (MvPolynomial I R))) →
    MarkedDeltaGeometricChart R L Γ(XR, UR) Γ(XL, UL) I J {j : M // j ≠ pole} a u r p := by
  intro bR bL XR XL cR cL PR PL UR UL algR algL algRL moduleL p
    a u r φ hProj hBase hOpen hInv basis pull hLarge hNe hGen hLI hSurj hKer
  let : IsIntegral XL := SmoothProperCurve.isIntegral_pullback_Spec_field bL
  let : IsProper cL := inferInstanceAs (IsProper (pullback.snd c bL))
  let : SmoothOfRelativeDimension 1 cL :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bL))
  let : Nonempty PL.supportComplement := hNe
  let sL (m : M) := markedSectionAfterBaseChange (S := L) c (marks m) (hMarks m)
  have hSL (m : M) : sL m ≫ cL = 𝟙 _ := pullback.lift_snd _ _ _
  have hDisj := originalMarkedSections_disjoint_ranges c marks hMarks hDistinct
  have hAff := markedPoleScalarChart_isAffine (Q := L)
    c (marks pole) (hMarks pole) n hn hAffine
  have hDist := markedSectionAfterBaseChange_pointwise_injective c marks hMarks
    hDistinct (IsLocalRing.closedPoint L)
  let hInside (j : {j : M // j ≠ pole}) : ⊤ ≤ sL j.val ⁻¹ᵁ PL.supportComplement :=
    markedSectionAfterBaseChange_lies_in_poleComplement c (marks pole) (marks j.val)
      (hMarks pole) (hMarks j.val) (hDisj j.val pole j.property) n hn
  exact markedDeltaGeometricChart_of_normalizedPoleChart cL sL hSL hDist pole hHyper n
    (Nat.pos_of_ne_zero hn) PL rfl hInv hAff hInside a u r p basis hLarge pull hGen hLI hSurj hKer
    (fun j z => normalizedChart_scalarEvaluations c marks hMarks pole n hn
      (fun a h => hDisj a pole h) φ hProj hBase hOpen j z)

end AnabelianGeometry.WeightFiltration
