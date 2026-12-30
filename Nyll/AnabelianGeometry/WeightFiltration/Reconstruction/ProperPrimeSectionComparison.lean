/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HighGenusPointParameterFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeSectionComparison

/-! # A prime-field comparison test for arbitrary sections in genus at least two -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- Over a finite-type coefficient model, the chosen sections supply a
finite-type test even before the pole complements have been made affine. -/
theorem primeSectionComparison_of_high_genus
    {K : Type} [Field K] [CharZero K] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra K Ω] (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    {C D : Scheme} (c : C ⟶ Spec (.of R)) (d : D ⟶ Spec (.of R))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of R) ⟶ C) (n : Spec (.of R) ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hC : 2 ≤ geometricGenus K (pullback.snd c (Spec.algebraMap R K)))
    (hD : 2 ≤ geometricGenus K (pullback.snd d (Spec.algebraMap R K))) :
    HasPrimeSectionComparison Ω (Spec.algebraMap R K) c d m n := by
  obtain ⟨T, hRT, _, hfrac, S, hTS, hS, ⟨F⟩⟩ :=
    exists_onePointParameterFamily_of_high_genus Ω R hR c d m n hm hn hC hD
  let b := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom)
  let g := Spec.algebraMap T K
  have hcomp : g ≫ b = Spec.algebraMap R K := by
    unfold g b
    rw [Spec.algebraMap, ← Spec.map_comp]
    rfl
  have : SmoothOfRelativeDimension 1 (pullback.snd c b) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c b) inferInstance
  have : SmoothOfRelativeDimension 1 (pullback.snd d b) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  refine HasPrimeSectionComparison.of_baseChange (Spec.algebraMap R K)
    c d m n hm hn b g hcomp ?_
  exact NativeMarkedParameterFamily.hasPrimeSectionComparison Ω T S hTS hS
    (pullback.snd c b) (pullback.snd d b)
    (baseChangeBoundarySection c b m hm) (baseChangeBoundarySection d b n hn)
    (baseChangeBoundarySection_snd c b m hm) (baseChangeBoundarySection_snd d b n hn) F

end AnabelianGeometry.WeightFiltration
