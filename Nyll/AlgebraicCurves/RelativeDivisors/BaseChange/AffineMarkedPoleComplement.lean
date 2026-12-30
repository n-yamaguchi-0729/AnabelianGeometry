/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveTwoAffineCover
public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.SchemeTheory.Descent.CommonAffineCoefficientModel
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.IntegralMarkedPoleBasis

/-! # Affine complements of the original marked sections -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace AlgebraicCurves.RelativeDivisors

universe u

/-- The complement of the actual marked section over a local base is the
same affine chart for every positive power of its ideal. -/
theorem isAffineOpen_markedPoleComplement
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (s : Spec (.of R) ⟶ C) (hs : s ≫ c = 𝟙 _) (n : ℕ) (hn : n ≠ 0) :
    IsAffineOpen (s.ker ^ n).supportComplement := by
  let m : SchemeHomOver (𝟙 (Spec (.of R))) c := ⟨s, hs⟩
  obtain ⟨cover, _, hCover⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_section R c m
  have hsq : IsClosedImmersion (s ≫ c) := by rw [hs]; infer_instance
  let : IsClosedImmersion s := IsClosedImmersion.of_comp s c
  have hOpen : (s.ker ^ n).supportComplement = cover.U1 := by
    apply SetLike.coe_injective
    rw [hCover]
    change ((s.ker ^ n).support : Set C)ᶜ = (Set.range s.base)ᶜ
    rw [Scheme.IdealSheafData.support_pow _ n hn, Scheme.Hom.support_ker,
      s.isClosedEmbedding.isClosed_range.closure_eq]
  rw [hOpen]
  exact cover.isAffineOpen_U1

end AlgebraicCurves.RelativeDivisors


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover (specMap)

namespace AlgebraicCurves.RelativeDivisors

universe u

/-- A single coefficient subalgebra makes all distinguished single-pole
complements affine on the original marked family. -/
theorem exists_common_affine_markedPoleComplements
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (c : X ⟶ Spec (.of R)) [IsProper c]
    {I : Type u} [Finite I]
    (σ : I → (Spec (.of R) ⟶ X)) (hσ : ∀ i, σ i ≫ c = 𝟙 _)
    [SmoothOfRelativeDimension 1 (pullback.snd c (specMap R K))]
    [GeometricallyIntegral (pullback.snd c (specMap R K))]
    (s : Finset K) :
    ∃ T : Subalgebra R K, T.FG ∧ (↑s : Set K) ⊆ T ∧ ∀ i,
      IsAffineOpen
        (markedSectionAfterBaseChange (S := T) c (σ i) (hσ i)).ker.supportComplement := by
  let U (i : I) := (σ i).ker.supportComplement
  let f (i : I) := (U i).ι ≫ c
  let : ∀ i, QuasiCompact (f i) := fun i => inferInstanceAs (QuasiCompact ((U i).ι ≫ c))
  let : ∀ i, QuasiSeparated (f i) := fun i => inferInstanceAs (QuasiSeparated ((U i).ι ≫ c))
  have hChart (S : Type u) [CommRing S] [Algebra R S] (i : I) :
      IsAffineOpen (markedSectionAfterBaseChange (S := S) c (σ i) (hσ i)).ker.supportComplement ↔
        IsAffine (pullback (f i) (specMap R S)) := by
    let π := pullback.fst c (specMap R S)
    have hOpen : π ⁻¹ᵁ U i =
        (markedSectionAfterBaseChange (S := S) c (σ i) (hσ i)).ker.supportComplement := by
      simpa only [U, pow_one] using markedPoleComplement_preimage (S := S) c (σ i) (hσ i) 1
    have hPB := (isPullback_morphismRestrict π (U i)).paste_vert
      (IsPullback.of_hasPullback c (specMap R S))
    rw [← hOpen]
    change IsAffine (π ⁻¹ᵁ U i : Scheme) ↔ IsAffine (pullback (f i) (specMap R S))
    constructor
    · intro h
      let : IsAffine (π ⁻¹ᵁ U i : Scheme) := h
      exact IsAffine.of_isIso hPB.isoPullback.inv
    · intro h
      let : IsAffine (pullback (f i) (specMap R S)) := h
      exact IsAffine.of_isIso hPB.isoPullback.hom
  let : ∀ i, IsAffine (pullback (f i) (specMap R K)) := fun i => by
    apply (hChart K i).mp
    let q := markedSectionAfterBaseChange (S := K) c (σ i) (hσ i)
    have hq : q ≫ pullback.snd c (specMap R K) = 𝟙 _ := pullback.lift_snd _ _ _
    simpa only [q, pow_one] using
      isAffineOpen_markedPoleComplement (pullback.snd c (specMap R K)) q hq 1 one_ne_zero
  obtain ⟨T, hTG, hsT, hA⟩ := exists_fg_subalgebra_common_affine_pullback f s
  exact ⟨T, hTG, hsT, fun i => (hChart T i).mpr (hA i)⟩

end AlgebraicCurves.RelativeDivisors
