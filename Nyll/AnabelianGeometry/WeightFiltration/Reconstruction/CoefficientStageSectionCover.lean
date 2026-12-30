/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenericPointCoefficientStage
public import Nyll.SchemeTheory.Descent.SectionCoverageOutsideOpen
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable

/-! # A single coefficient stage covering all points outside an open -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- Spread the sections covering the geometric complement over a field of
definition. Over the resulting coefficient stage a single denominator
suffices for all field-valued points of the complement. -/
theorem exists_coefficientStage_sectionCover
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℤ K]
    {T : Type} [CommRing T] [Algebra.FiniteType ℤ T]
    {X Y : Scheme} (d : Y ⟶ Spec (.of T)) [LocallyOfFinitePresentation d]
    [IsSeparated d] [QuasiCompact d] (ρ : T →+* K) (a : X ⟶ Y) (c : X ⟶ Spec (.of K))
    (ha : IsPullback a c d (Spec.map (CommRingCat.ofHom ρ)))
    (U : Y.Opens) {I : Type*} [Finite I] (s : I → (Spec (.of K) ⟶ X))
    (hs : ∀ i, s i ≫ c = 𝟙 _)
    (hU : ∀ x : X, a x ∉ U → ∃ i, x ∈ Set.range (s i)) :
    ∃ R : Subalgebra ℤ K, R.FG ∧ IsFractionRing R K ∧
      ∃ (ψ : T →+* R) (q : I → (Spec (.of R) ⟶ Y)) (r : R),
        (algebraMap R K).comp ψ = ρ ∧
        (∀ i, q i ≫ d = Spec.map (CommRingCat.ofHom ψ)) ∧
        r ≠ 0 ∧ ∀ {κ : Type} [Field κ] (χ : R →+* κ), χ r ≠ 0 →
          ∀ p : Spec (.of κ) ⟶ Y, p ≫ d =
            Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom ψ) →
          p (IsLocalRing.closedPoint κ) ∉ U →
          ∃ i, p = Spec.map (CommRingCat.ofHom χ) ≫ q i := by
  have hq (i : I) : (s i ≫ a) ≫ d = Spec.map (CommRingCat.ofHom ρ) := by
    rw [Category.assoc, ha.w, ← Category.assoc, hs, Category.id_comp]
  obtain ⟨R, hR, hfrac, ψ, q, hψ, hd, hgen⟩ :=
    exists_simultaneous_point_coefficientStage d ρ (fun i => s i ≫ a) hq
  have : Algebra.FiniteType ℤ R := R.fg_iff_finiteType.mp hR
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let b := Spec.algebraMap R K
  let k := Spec.map (CommRingCat.ofHom ψ)
  have hbk : b ≫ k = Spec.map (CommRingCat.ofHom ρ) := by
    unfold b k
    rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  let f := pullback.snd d k
  let j := pullback.fst d k
  let u : X ⟶ pullback d k := pullback.lift a (c ≫ b) (by
    rw [Category.assoc, hbk]
    exact ha.w)
  have hu : IsPullback u c f b := by
    refine IsPullback.of_right (h₁₂ := j) (v₁₃ := d) (h₂₂ := k)
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback d k)
    rw [show u ≫ j = a from pullback.lift_fst _ _ _, hbk]
    exact ha
  let n (i : I) : Spec (.of R) ⟶ pullback d k :=
    pullback.lift (q i) (𝟙 _) ((hd i).trans (Category.id_comp k).symm)
  have hn (i : I) : n i ≫ f = 𝟙 _ := pullback.lift_snd _ _ _
  have hsec (i : I) : s i ≫ u = b ≫ n i := by
    apply pullback.hom_ext
    · simp only [u, n, Category.assoc, pullback.lift_fst]
      exact (hgen i).symm
    · simp only [u, n, Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [← Category.assoc, hs i, Category.id_comp]
  have hb : b (⊥ : PrimeSpectrum K) = (⊥ : PrimeSpectrum R) := by
    apply PrimeSpectrum.ext
    change (⊥ : Ideal K).comap (algebraMap R K) = ⊥
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  let W := j ⁻¹ᵁ U
  have hcover (x : ↥(pullback d k : Scheme)) (hx : f x = (⊥ : PrimeSpectrum R))
      (hw : x ∉ W) :
      ∃ i, x ∈ Set.range (n i) := by
    have hx' : x ∈ Set.range u := by
      rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback hu]
      exact ⟨_, hb.trans hx.symm⟩
    obtain ⟨z, rfl⟩ := hx'
    have hz : a z ∉ U := by
      rw [← show u ≫ j = a from pullback.lift_fst _ _ _]
      exact hw
    obtain ⟨i, hi⟩ := hU z hz
    rw [range_section_of_baseChange hu (hn i) (hs i) (hsec i)] at hi
    exact ⟨i, hi⟩
  obtain ⟨r, hr, h⟩ := f.exists_nonzero_fieldPoint_outside_eq_section W n hn hcover
  refine ⟨R, hR, hfrac, ψ, q, r, hψ, hd, hr, ?_⟩
  intro κ hκ χ hχ p hp hpu
  let t := Spec.map (CommRingCat.ofHom χ)
  let y := pullback.lift p t hp
  have hy : y ≫ f = t := pullback.lift_snd _ _ _
  have hj : y ≫ j = p := pullback.lift_fst _ _ _
  have ht : r ∉ (f (y (IsLocalRing.closedPoint κ)) : PrimeSpectrum R).asIdeal := by
    change r ∉ ((y ≫ f) (IsLocalRing.closedPoint κ) : PrimeSpectrum R).asIdeal
    rw [hy, Subsingleton.elim (IsLocalRing.closedPoint κ) (⊥ : PrimeSpectrum κ)]
    exact hχ
  have hw : y (IsLocalRing.closedPoint κ) ∉ W := by
    rw [← hj] at hpu
    exact hpu
  obtain ⟨i, hi⟩ := h y ht hw
  refine ⟨i, ?_⟩
  rw [← hj, hi, hy, Category.assoc, show n i ≫ j = q i from pullback.lift_fst _ _ _]

end AnabelianGeometry.WeightFiltration
