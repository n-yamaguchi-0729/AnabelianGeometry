/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.LocallyFreePushforwardFibre
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IEqZeroSchemeIdeal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.FinrankH0UnitFibreEqOne
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackSectionTransposeSectionEqZeroIff
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackMapCounitAppNeZero
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorIEqLineBundleIsoTensorPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.EvaluationSection

/-! Identifying line bundles of relative divisors. -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve

theorem exists_relEffCartierDiv_lineBundle_iso_of_forall_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (𝟙_ (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).Modules)).H1 = g)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1) :
    ∃ (D : RelEffCartierDiv c g t) (N : T.Modules), Scheme.Modules.IsInvertible N ∧
      Nonempty (D.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N) ∧
      ∀ (d' : ℕ) (D' : RelEffCartierDiv c d' t) (N' : T.Modules), Scheme.Modules.IsInvertible N' →
        Nonempty (D'.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N')
          → D'.I = D.I := by
  have rank := isLocallyFreeOfRank_pushforward_of_forall_fibre R c ε h𝔉 t M hM 1 hfib
  obtain ⟨N, L, hn, hl, ⟨shift⟩, s, test⟩ :=
    evaluationSection c t hM rank
      (pullback_map_counit_app_ne_zero_of_forall_fibre R c ε h𝔉 t M hM hfib)
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have fibre (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (.of k) ⟶ T) :
      ∃ D : RelEffCartierDiv c g (x ≫ t),
        D.I = (Scheme.Modules.zeroSchemeIdeal s).comap (mapOnProdOver c x rfl) := by
    obtain ⟨σ, nonzero, ideal⟩ := test x
    let y := x ≫ t
    have charts : Nonempty (pullback c y).TwoAffineOpenCover := by
      obtain ⟨F, _⟩ := h𝔉 0
      let : Algebra R k := (Spec.preimage y).hom.toAlgebra
      have eq : Spec.map (CommRingCat.ofHom (algebraMap R k)) = y := by
        change Spec.map (CommRingCat.ofHom (Spec.preimage y).hom) = y
        rw [CommRingCat.ofHom_hom, Spec.map_preimage]
      rw [← eq]
      exact ⟨(F.baseChangeData k).twoAffineOpenCover⟩
    obtain ⟨V⟩ := charts
    let p := mapOnProdOver c x (rfl : x ≫ t = y)
    obtain ⟨W, ⟨h0⟩, ⟨h1⟩⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback
      c t M x (pullback.snd c y) p (isPullback_mapOnProdOver c x rfl) _ (Iso.refl _) V
    obtain ⟨vanish, dim⟩ := hfib k x W
    let u := fibreIso c (𝟙 _) y y (Category.comp_id y)
    obtain ⟨B, _, _, _, ⟨genus⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
      (fibreAt c (𝟙 _) y) (pullback.snd c y) u (fibreIso_hom_snd c _ y y (Category.comp_id y))
      V (𝟙_ _) (𝟙_ _) (Scheme.Modules.pullbackUnitIso u.hom).symm
    obtain ⟨D, zero, _⟩ := RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq
      (f := c) y (hM.pullback p) σ nonzero V g (by
        rw [h0.finrank_eq, h1.finrank_eq, dim, Module.finrank_zero_of_subsingleton,
          finrank_H0_unit_fibre_eq_one c k y V, ← genus.finrank_eq, hg k y B]
        omega)
    exact ⟨D, zero.trans ideal⟩
  obtain ⟨D, _, iso, _⟩ := RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal
    (f := c) (g := t) hl s g fibre
  let presentation := iso.symm ≪≫ shift
  refine ⟨D, N, hn, ⟨presentation⟩, ?_⟩
  rintro d E P hp ⟨e⟩
  exact relEffCartierDiv_I_eq_of_lineBundle_iso_tensor_pullback_of_forall_fibre
    R c ε h𝔉 t M hM hfib E D P N hp hn e presentation

end AlgebraicGeometry.RelPicard
