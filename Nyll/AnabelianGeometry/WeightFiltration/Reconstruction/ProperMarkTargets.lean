/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CoefficientStageSectionCover
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGaloisModelTower
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteGaloisSplitGeometricBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.ActualPoleCharts
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperMarkAvoidance

/-! # A finite list of possible images of a proper model's auxiliary section -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

/-- After one finite Galois extension and a finite-type coefficient enlargement,
the image of the auxiliary section under every prime-field isomorphism comes
from one of finitely many actual sections of the target model. -/
theorem exists_finite_proper_mark_targets
    {T : Type} [CommRing T] [IsDomain T] [Algebra.FiniteType ℤ T]
    (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]
    [IsAlgClosed Ω] (E : FiniteGaloisIntermediateField k Ω) [Algebra T E] [IsFractionRing T E]
    {C D : Scheme} [IsIntegral D]
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of T) ⟶ C) (hm : m ≫ c = 𝟙 _)
    (hC : 2 ≤ geometricGenus E (pullback.snd c (Spec.algebraMap T E)))
    (hD : 2 ≤ geometricGenus E (pullback.snd d (Spec.algebraMap T E))) :
    ∃ (L : FiniteGaloisIntermediateField k Ω) (hEL : E ≤ L),
      let F := finiteGaloisOverStage hEL
      ∃ (I : Type) (_ : Finite I) (R : Subalgebra ℤ F), R.FG ∧ IsFractionRing R F ∧
      ∃ (ψ : T →+* R) (q : I → (Spec (.of R) ⟶ D)) (r : R),
        (algebraMap R F).comp ψ = (algebraMap E F).comp (algebraMap T E) ∧
        (∀ i, q i ≫ d = Spec.map (CommRingCat.ofHom ψ)) ∧
        r ≠ 0 ∧ ∀ {p : ℕ} [Fact p.Prime] (χ : R →+* ZMod p), χ r ≠ 0 →
          ∀ y : Spec (.of (ZMod p)) ⟶ D, y ≫ d =
            Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom ψ) →
          MarkedIsomorphismAt c d (y ≫ d) ((y ≫ d) ≫ m) y →
          ∃ i, y = Spec.map (CommRingCat.ofHom χ) ≫ q i := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨U, hη, hU⟩ := exists_open_avoiding_marked_images E c d m hm hC hD
  let b := Spec.algebraMap T E
  let dE := pullback.snd d b
  let j := pullback.fst d b
  let W := j ⁻¹ᵁ U
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : SmoothOfRelativeDimension 1 dE :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  have : IsDominant b := fractionField_dominant T E
  have : IsDominant j := isDominant_pullback_fst_of_isOpenMap d b d.isOpenMap
  obtain ⟨z, hz⟩ := j.denseRange.exists_mem_open U.isOpen ⟨_, hη⟩
  have : Nonempty W := ⟨⟨z, hz⟩⟩
  have : IsGalois E Ω := IsGalois.tower_top_of_isGalois k E Ω
  let l := Spec.algebraMap E Ω
  have : Nonempty (pullback l (W.ι ≫ dE) : Scheme) :=
    markedCoefficientOpen_nonempty (E := Ω) (W.ι ≫ dE)
  let I := ↥((Set.range (coefficientModelMap l dE W.ι ≫ (pullbackSymmetry l dE).hom))ᶜ)
  obtain ⟨hI, S, hS⟩ := exists_finiteGalois_split_geometricOpenBoundary_above E Ω dE W.ι
  obtain ⟨L, hEL, hSL⟩ := exists_finiteGaloisOverStage_above E S
  let F := finiteGaloisOverStage hEL
  obtain ⟨s, hs, _, hsU⟩ := hS F hSL
  have : Finite I := hI
  let a := Spec.algebraMap E F
  let ρ := (algebraMap E F).comp (algebraMap T E)
  have hρ : a ≫ b = Spec.map (CommRingCat.ofHom ρ) := by
    unfold a b ρ
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  let g := pullback.fst dE a ≫ j
  let f := pullback.snd dE a
  have hcart : IsPullback g f d (Spec.map (CommRingCat.ofHom ρ)) :=
    hρ ▸ (IsPullback.of_hasPullback dE a).paste_horiz (IsPullback.of_hasPullback d b)
  have hcover (x : ↥(pullback dE a : Scheme)) (hx : g x ∉ U) :
      ∃ i : I, x ∈ Set.range (s i) := by
    apply Set.mem_iUnion.mp
    rw [← hsU, geometricBoundary_range_projection, Scheme.Opens.range_ι]
    exact hx
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : Algebra.EssFiniteType T E :=
    Algebra.EssFiniteType.of_isLocalization E (nonZeroDivisors T)
  have : Algebra.EssFiniteType ℤ E := Algebra.EssFiniteType.comp ℤ T E
  have : Algebra.EssFiniteType ℤ F := Algebra.EssFiniteType.comp ℤ E F
  obtain ⟨R, hR, hfrac, ψ, q, r, hψ, hq, hr, hcov⟩ :=
    exists_coefficientStage_sectionCover d ρ g f hcart U s hs hcover
  refine ⟨L, hEL, I, hI, R, hR, hfrac, ψ, q, r, hψ, hq, hr, ?_⟩
  intro p hp χ hχ y hy h
  exact hcov χ hχ y hy (hU y h)

end AnabelianGeometry.WeightFiltration
