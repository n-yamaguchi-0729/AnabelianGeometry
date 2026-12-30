/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisNormalizedAway
public import Nyll.SchemeTheory.Morphisms.AffineChartPullback

/-! # Normalized pole functions in the common coefficient tower -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- The normalized pole functions given by the presentation at a common
coefficient stage specialize to the very same functions at any further
stage or field fibre. The conclusion is the literal restricted map of
sections, obtained by comparing the two maps to the original chart. -/
theorem markedPoleFunctions_appLE_commonTower
    {R A S Q : Type} [CommRing R] [CommRing A] [CommRing S] [CommRing Q]
    [Algebra R A] [Algebra R S] [Algebra R Q]
    [Algebra A S] [Algebra A Q] [Algebra S Q]
    [IsScalarTower R S Q] [IsScalarTower A S Q]
    {X : Scheme} (c : X ⟶ Spec (.of R)) [IsSeparated c]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) :
    let bA := specMap R A
    let bS := specMap R S
    let bQ := specMap R Q
    let XA := pullback c bA
    let XS := pullback c bS
    let XQ := pullback c bQ
    let cA := pullback.snd c bA
    let cS := pullback.snd c bS
    let cQ := pullback.snd c bQ
    let πA := pullback.fst c bA
    let πS := pullback.fst c bS
    let πQ := pullback.fst c bQ
    let UA := ((markedSectionAfterBaseChange (S := A) c σ hσ).ker ^ n).supportComplement
    let US := ((markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n).supportComplement
    let UQ := ((markedSectionAfterBaseChange (S := Q) c σ hσ).ker ^ n).supportComplement
    ∀ (gS : XS ⟶ XA) (gQ : XQ ⟶ XA)
      (_hgS : gS ≫ πA = πS) (_hgQ : gQ ≫ πA = πQ)
      (_hbaseS : gS ≫ cA = cS ≫ specMap A S) (_hbaseQ : gQ ≫ cA = cQ ≫ specMap A Q)
      (hUS : US = gS ⁻¹ᵁ UA) (hUQ : UQ = gQ ⁻¹ᵁ UA),
      ∃ (φ : XQ ⟶ XS) (_hφ : IsPullback φ cQ cS (specMap S Q))
        (_hπ : φ ≫ πS = πQ) (hOpen : UQ = φ ⁻¹ᵁ US),
        ∀ t : Γ(XA, UA),
          φ.appLE US UQ hOpen.le (gS.appLE UA US hUS.le t) = gQ.appLE UA UQ hUQ.le t := by
  intro bA bS bQ XA XS XQ cA cS cQ πA πS πQ UA US UQ gS gQ hgS hgQ hbaseS hbaseQ hUS hUQ
  let b := specMap S Q
  have hb : b ≫ bS = bQ := Algebra.Descent.specMap_tower R S Q
  let φ : XQ ⟶ XS := pullback.lift πQ (cQ ≫ b) (by
    rw [Category.assoc, hb]
    exact pullback.condition)
  have hπ : φ ≫ πS = πQ := pullback.lift_fst _ _ _
  have hbase : φ ≫ cS = cQ ≫ b := pullback.lift_snd _ _ _
  have hcart : IsPullback φ cQ cS b := by
    refine IsPullback.of_right ?_ hbase (IsPullback.of_hasPullback c bS)
    rw [hπ, hb]
    exact IsPullback.of_hasPullback c bQ
  have hχ : φ ≫ gS = gQ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hgS, hπ, hgQ]
    · rw [Category.assoc, hbaseS, ← Category.assoc, hbase, Category.assoc,
        Algebra.Descent.specMap_tower A S Q, hbaseQ]
  have hOpen : UQ = φ ⁻¹ᵁ US := by
    apply SetLike.coe_injective
    ext z
    change z ∈ UQ ↔ φ z ∈ US
    rw [hUS, hUQ]
    change gQ z ∈ UA ↔ gS (φ z) ∈ UA
    exact iff_of_eq (congrArg (fun a : XQ ⟶ XA => a z ∈ UA) hχ.symm)
  refine ⟨φ, hcart, hπ, hOpen, ?_⟩
  intro t
  subst gQ
  exact congrArg (fun a : Γ(XA, UA) ⟶ Γ(XQ, UQ) => a t)
    (Scheme.Hom.appLE_comp_appLE φ gS UA US UQ hUS.le hOpen.le)

end AnabelianGeometry.WeightFiltration
