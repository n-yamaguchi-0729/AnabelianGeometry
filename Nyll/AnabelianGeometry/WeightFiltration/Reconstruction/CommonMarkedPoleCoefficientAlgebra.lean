/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.AffineMarkedPoleComplement
public import Nyll.SchemeTheory.Descent.CommonAffineCoefficientModel

/-! # Affine pole complements over one common coefficient ring -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem markedComplement_isAffine_iff
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsSeparated c]
    (s : Spec (.of R) ⟶ X) (hs : s ≫ c = 𝟙 _) :
    IsAffineOpen (markedSectionAfterBaseChange (S := S) c s hs).ker.supportComplement ↔
      IsAffine (pullback (s.ker.supportComplement.ι ≫ c) (specMap R S)) := by
  let U := s.ker.supportComplement
  let b := specMap R S
  let π := pullback.fst c b
  have h := (isPullback_morphismRestrict π U).paste_vert (IsPullback.of_hasPullback c b)
  have hOpen : π ⁻¹ᵁ U = (markedSectionAfterBaseChange (S := S) c s hs).ker.supportComplement :=
    by simpa only [U, pow_one] using markedPoleComplement_preimage (S := S) c s hs 1
  rw [← hOpen]
  change IsAffine (π ⁻¹ᵁ U : Scheme) ↔ IsAffine (pullback (U.ι ≫ c) b)
  constructor
  · intro hAff
    let : IsAffine (π ⁻¹ᵁ U : Scheme) := hAff
    exact IsAffine.of_isIso h.isoPullback.inv
  · intro hAff
    let : IsAffine (pullback (U.ι ≫ c) b) := hAff
    exact IsAffine.of_isIso h.isoPullback.hom

/-- Both split marked curves have affine single-pole complements over the same
finitely generated enlargement of the coefficient ring. -/
theorem exists_common_fg_affine_markedPoleComplements
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (c : X ⟶ Spec (.of R)) (d : Y ⟶ Spec (.of R)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    {I J : Type u} [Finite I] [Finite J]
    (s : I → (Spec (.of R) ⟶ X)) (t : J → (Spec (.of R) ⟶ Y))
    (hs : ∀ i, s i ≫ c = 𝟙 _) (ht : ∀ j, t j ≫ d = 𝟙 _) (a : Finset K) :
    ∃ T : Subalgebra R K, T.FG ∧ (↑a : Set K) ⊆ T ∧
      (∀ i, IsAffineOpen
        (markedSectionAfterBaseChange (S := T) c (s i) (hs i)).ker.supportComplement) ∧
      (∀ j, IsAffineOpen
        (markedSectionAfterBaseChange (S := T) d (t j) (ht j)).ker.supportComplement) := by
  let : SmoothOfRelativeDimension 1 (pullback.snd c (specMap R K)) := inferInstance
  let : SmoothOfRelativeDimension 1 (pullback.snd d (specMap R K)) := inferInstance
  let : GeometricallyIntegral (pullback.snd c (specMap R K)) := inferInstance
  let : GeometricallyIntegral (pullback.snd d (specMap R K)) := inferInstance
  obtain ⟨A, hA, ha, hAffA⟩ := exists_common_affine_markedPoleComplements c s hs a
  obtain ⟨B, hB, _, hAffB⟩ := exists_common_affine_markedPoleComplements d t ht (∅ : Finset K)
  let T := A ⊔ B
  let S : Subalgebra R K →o Subalgebra R K := OrderHom.id
  have hA_T : A ≤ T := le_sup_left
  have hB_T : B ≤ T := le_sup_right
  have hTransfer {W : Scheme} (e : W ⟶ Spec (.of R)) [IsSeparated e]
      (p : Spec (.of R) ⟶ W) (hp : p ≫ e = 𝟙 _) {U : Subalgebra R K} (hUT : U ≤ T)
      (hAff : IsAffineOpen (markedSectionAfterBaseChange (S := U) e p hp).ker.supportComplement) :
      IsAffineOpen (markedSectionAfterBaseChange (S := T) e p hp).ker.supportComplement := by
    let f := p.ker.supportComplement.ι ≫ e
    let : IsAffine (pullback f (SubalgebraStages.specHom S U)) :=
      (markedComplement_isAffine_iff (S := U) e p hp).mp hAff
    exact (markedComplement_isAffine_iff (S := T) e p hp).mpr
      (IsAffine.of_isPullback (SubalgebraStages.isPullback_trans S f hUT))
  exact ⟨T, hA.sup hB, ha.trans hA_T,
    fun i => hTransfer c (s i) (hs i) hA_T (hAffA i),
    fun j => hTransfer d (t j) (ht j) hB_T (hAffB j)⟩

end AnabelianGeometry.WeightFiltration
