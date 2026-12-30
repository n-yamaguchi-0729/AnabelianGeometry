/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralOnePointParameterFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenericFibreGenus
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CommonMarkedPoleCoefficientAlgebra

/-! # Once-punctured parameter families for arbitrary sections in genus at least two -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve AlgebraicCurves.RelativeDivisors
open CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

private theorem affine_section_complement_of_scalar_extension
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme}
    (c : X ⟶ Spec (.of R)) (m : Spec (.of R) ⟶ X) (hm : m ≫ c = 𝟙 _)
    (h : IsAffineOpen (markedSectionAfterBaseChange (S := S) c m hm).ker.supportComplement) :
    IsAffineOpen
      (baseChangeBoundarySection c (Spec.algebraMap R S) m hm).ker.supportComplement := by
  have he : baseChangeBoundarySection c (Spec.algebraMap R S) m hm =
      markedSectionAfterBaseChange (S := S) c m hm := by
    apply pullback.hom_ext
    · exact (baseChangeBoundarySection_fst c (Spec.algebraMap R S) m hm).trans
        (pullback.lift_fst _ _ _).symm
    · exact (baseChangeBoundarySection_snd c (Spec.algebraMap R S) m hm).trans
        (pullback.lift_snd _ _ _).symm
  rw [he]
  exact h

private theorem exists_onePoint_affine_stage
    {K : Type} [Field K] (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    {C D : Scheme} (c : C ⟶ Spec (.of R)) (d : D ⟶ Spec (.of R))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of R) ⟶ C) (n : Spec (.of R) ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _) :
    ∃ (T : Subalgebra ℤ K) (hRT : R ≤ T), T.FG ∧ IsFractionRing T K ∧
      let b := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom)
      IsAffineOpen (baseChangeBoundarySection c b m hm).ker.supportComplement ∧
      IsAffineOpen (baseChangeBoundarySection d b n hn).ker.supportComplement := by
  have : Algebra.FiniteType ℤ R := R.fg_iff_finiteType.mp hR
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  obtain ⟨T, hT, _, hM, hN⟩ := exists_common_fg_affine_markedPoleComplements c d
    (fun _ : Unit => m) (fun _ : Unit => n) (fun _ => hm) (fun _ => hn) (∅ : Finset K)
  have : IsFractionRing T K := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
    exact ⟨algebraMap R T a, algebraMap R T b, by
      simp only [← IsScalarTower.algebraMap_apply R T K]⟩
  have hTower : IsScalarTower ℤ R T := IsScalarTower.of_algebraMap_eq fun z => by
    change (z : T) = algebraMap R T (z : R)
    rw [map_intCast]
  have hTℤ : (T.restrictScalars ℤ).FG :=
    (T.restrictScalars ℤ).fg_top.mp
      (@Algebra.fg_trans' ℤ R T _ _ _ _ _ _ hTower (R.fg_top.mpr hR) (T.fg_top.mpr hT))
  have hRT : R ≤ T.restrictScalars ℤ := fun z hz => T.algebraMap_mem ⟨z, hz⟩
  exact ⟨T.restrictScalars ℤ, hRT, hTℤ, ‹IsFractionRing T K›,
    affine_section_complement_of_scalar_extension (S := T) c m hm (hM ()),
    affine_section_complement_of_scalar_extension (S := T) d n hn (hN ())⟩

/-- For each choice of the image section, the actual pair of models
has a one-point parameter family after a coefficient enlargement. -/
theorem exists_onePointParameterFamily_of_high_genus
    {K : Type} [Field K] [CharZero K] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    [Algebra K Ω] (R : Subalgebra ℤ K) (hR : R.FG) [IsFractionRing R K]
    {C D : Scheme} (c : C ⟶ Spec (.of R)) (d : D ⟶ Spec (.of R))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of R) ⟶ C) (n : Spec (.of R) ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hC : 2 ≤ geometricGenus K (pullback.snd c (Spec.algebraMap R K)))
    (hD : 2 ≤ geometricGenus K (pullback.snd d (Spec.algebraMap R K))) :
    ∃ (T : Subalgebra ℤ K) (hRT : R ≤ T), T.FG ∧ IsFractionRing T K ∧
      let b := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hRT).toRingHom)
      ∃ (S : Subalgebra ℤ K) (hTS : T ≤ S), S.FG ∧
        Nonempty (NativeMarkedParameterFamily K T S Unit Unit (Subalgebra.inclusion hTS).toRingHom
          (pullback.snd c b) (pullback.snd d b)
          (fun _ => baseChangeBoundarySection c b m hm)
          (fun _ => baseChangeBoundarySection d b n hn)
          (fun _ => baseChangeBoundarySection_snd c b m hm)
          (fun _ => baseChangeBoundarySection_snd d b n hn)) := by
  obtain ⟨T, hRT, hT, hFrac, hM, hN⟩ := exists_onePoint_affine_stage R hR c d m n hm hn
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
  have hgC := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback c b) hcomp
  have hgD := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback d b) hcomp
  refine ⟨T, hRT, hT, hFrac, ?_⟩
  exact exists_onePointParameterFamily Ω T hT
    (pullback.snd c b) (pullback.snd d b)
    (baseChangeBoundarySection c b m hm) (baseChangeBoundarySection d b n hn)
    (baseChangeBoundarySection_snd c b m hm) (baseChangeBoundarySection_snd d b n hn)
    (hC.trans_eq hgC.symm) (hD.trans_eq hgD.symm) hM hN

end AnabelianGeometry.WeightFiltration
