/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleNormalizedTower
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.IntegralMarkedPoleBasis
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback
public import Nyll.SchemeTheory.Descent.AffineActionCoordinates

/-! # Normalization of the integral pole basis under coefficient extension -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The normalized functions of the integral pole basis restrict to the
normalized functions of an actual basis on each literal scalar fibre. -/
theorem exists_away_normalized_markedPoleBasis
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) :
    ∃ r : R, r ≠ 0 ∧
      let A := Localization.Away r
      let bA := specMap R A
      let XA := pullback c bA
      let cA := pullback.snd c bA
      let IA := (markedSectionAfterBaseChange (S := A) c σ hσ).ker ^ n
      let UA := IA.supportComplement
      let : Module A Γ(IA.invModule, ⊤) := moduleSectionsOfHom cA IA.invModule ⊤
      ∃ (q : ℕ) (basisA : Module.Basis (Fin q) A Γ(IA.invModule, ⊤))
        (hIA : IA.IsInvertible),
        let a (i : Fin q) := markedPoleSectionFunction IA hIA (basisA i)
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra A S] [IsScalarTower R A S],
          let bS := specMap R S
          let XS := pullback c bS
          let cS := pullback.snd c bS
          let IS := (markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n
          let US := IS.supportComplement
          let : Module S Γ(IS.invModule, ⊤) := moduleSectionsOfHom cS IS.invModule ⊤
          ∃ (φ : XS ⟶ XA)
            (_hφ : IsPullback φ cS cA (specMap A S))
            (_hProjection : φ ≫ pullback.fst c bA = pullback.fst c bS)
            (hOpen : US = φ ⁻¹ᵁ UA) (hIS : IS.IsInvertible)
            (basisS : Module.Basis (Fin q) S Γ(IS.invModule, ⊤)),
            ∀ i, markedPoleSectionFunction IS hIS (basisS i) =
              φ.appLE UA US hOpen.le (a i) := by
  obtain ⟨r, hr, q, basisA, mA, eA, hmA, heA, hFibre⟩ :=
    exists_away_basis_of_markedPoleSections c σ hσ n
  let A := Localization.Away r
  let bA := specMap R A
  let cA := pullback.snd c bA
  let πA := pullback.fst c bA
  let σA := markedSectionAfterBaseChange (S := A) c σ hσ
  let IA := σA.ker ^ n
  let UA := IA.supportComplement
  let : IsProper cA := inferInstanceAs (IsProper (pullback.snd c bA))
  let : SmoothOfRelativeDimension 1 cA :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bA))
  have hσA : σA ≫ cA = 𝟙 _ := pullback.lift_snd _ _ _
  have hIA : IA.IsInvertible := (Scheme.Hom.isInvertible_ker_of_comp_eq_id σA hσA).pow n
  refine ⟨r, hr, q, basisA, hIA, ?_⟩
  intro a S hSR hRS hAS hTower bS XS cS IS US modS
  let πS := pullback.fst c bS
  let b := specMap A S
  have hb : b ≫ bA = bS := Algebra.Descent.specMap_tower R A S
  let φ : XS ⟶ pullback c bA :=
    pullback.lift πS (cS ≫ b) (by rw [Category.assoc, hb]; exact pullback.condition)
  have hπ : φ ≫ πA = πS := pullback.lift_fst _ _ _
  have hc : φ ≫ cA = cS ≫ b := pullback.lift_snd _ _ _
  have hCart : IsPullback φ cS cA b := by
    refine IsPullback.of_right ?_ hc (IsPullback.of_hasPullback c bA)
    rw [hπ, hb]
    exact IsPullback.of_hasPullback c bS
  let : IsProper cS := inferInstanceAs (IsProper (pullback.snd c bS))
  let : SmoothOfRelativeDimension 1 cS :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bS))
  let σS := markedSectionAfterBaseChange (S := S) c σ hσ
  have hσS : σS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
  have hI : (σ.ker ^ n).IsInvertible := (Scheme.Hom.isInvertible_ker_of_comp_eq_id σ hσ).pow n
  have hIS : IS.IsInvertible := (Scheme.Hom.isInvertible_ker_of_comp_eq_id σS hσS).pow n
  have hA : (σ.ker ^ n).comap πA = IA := markedIdealPower_comap (S := A) c σ hσ n
  have hS : (σ.ker ^ n).comap πS = IS := markedIdealPower_comap (S := S) c σ hσ n
  have hAS : IA.comap φ = IS := by rw [← hA, ← Scheme.IdealSheafData.comap_comp, hπ, hS]
  have hOpen : US = φ ⁻¹ᵁ UA := by
    apply SetLike.coe_injective
    change ((IS.support : Set XS)ᶜ) = φ ⁻¹' ((IA.support : Set ↥(pullback c bA : Scheme))ᶜ)
    rw [← hAS, Scheme.IdealSheafData.support_comap, Set.preimage_compl]
    rfl
  obtain ⟨mS, eS, basisS, hmS, heS, hbasis⟩ := hFibre S
  have hCalc := markedPoleSectionFunction_towerBaseChange c cA cS πA πS φ hπ
    hI hIA hIS hA hS hAS mA mS hmA hmS eA eS heA heS
    (affineChartPullback_scalar cA cS φ hc UA US (markedPoleComplement_baseChange_le φ hAS))
  refine ⟨φ, hCart, hπ, hOpen, hIS, basisS, fun i => ?_⟩
  rw [hbasis i]
  exact hCalc (basisA i)

end AnabelianGeometry.WeightFiltration
