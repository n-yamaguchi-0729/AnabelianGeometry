/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AffineParameterStage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HighGenusPointParameterFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeOnePointParameterLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PointedLiftAt

/-! # The single affine parameter algebra controlling a prescribed pair of sections -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- A pair of sections on proper models of genus at least two admits
a parameter stage whose residue point lifts recover isomorphisms on the
original models at any given discrete valuation ring. -/
theorem exists_pointedLift_parameterStage
    {K : Type} [Field K] [CharZero K] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra K Ω] (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    {C D : Scheme} (c : C ⟶ Spec (.of R)) (d : D ⟶ Spec (.of R))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of R) ⟶ C) (n : Spec (.of R) ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hC : 2 ≤ geometricGenus K (pullback.snd c (Spec.algebraMap R K)))
    (hD : 2 ≤ geometricGenus K (pullback.snd d (Spec.algebraMap R K))) :
    ∃ P : AffineParameterStage R,
      ∀ {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (η : R →+* A),
        P.LiftsAt η → PointedLiftAt (Spec.map (CommRingCat.ofHom (residue A)))
          (Spec.map (CommRingCat.ofHom η)) c d m n hm hn := by
  obtain ⟨T, hRT, _, _, S, hTS, hS, ⟨F⟩⟩ :=
    exists_onePointParameterFamily_of_high_genus Ω R hR c d m n hm hn hC hD
  let τ := Equiv.refl Unit
  let P : AffineParameterStage R :=
    { coeff := S
      contains := hRT.trans hTS
      fg := hS
      parameter := F.parameter τ
      ring := F.ring τ
      algebra := F.algebra τ
      finiteType := F.finiteType τ
      genericFinite := F.genericFinite τ
      genericEtale := F.genericEtale τ }
  refine ⟨P, ?_⟩
  intro A hA hdom hdvr η hη
  obtain ⟨γ, hγ, hL⟩ := hη
  let b := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom)
  let a := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hTS).toRingHom)
  let t := Spec.map (CommRingCat.ofHom γ)
  have hcomp : (t ≫ a) ≫ b = Spec.map (CommRingCat.ofHom η) := by
    unfold t a b
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : R →+* A => Spec.map (CommRingCat.ofHom f)) hγ
  have : SmoothOfRelativeDimension 1 (pullback.snd c b) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c b) inferInstance
  have : SmoothOfRelativeDimension 1 (pullback.snd d b) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  apply PointedLiftAt.of_baseChange hcomp
  apply PointedLiftAt.of_baseChange (show t ≫ a = t ≫ a from rfl)
  exact F.compact_lifts_of_parameterLifts (Subalgebra.inclusion hTS).toRingHom
    (pullback.snd c b) (pullback.snd d b)
    (fun _ => baseChangeBoundarySection c b m hm) (fun _ => baseChangeBoundarySection d b n hn)
    (fun _ => baseChangeBoundarySection_snd c b m hm)
    (fun _ => baseChangeBoundarySection_snd d b n hn) γ hL

end AnabelianGeometry.WeightFiltration
