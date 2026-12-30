/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBijectiveKerBaseChangeHomSurjectiveUnitApp
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Curves.IdealTwistFibreCohomology
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal

/-! # Lifting sections of a pole divisor to the original curve -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve

open NeronModelInfra CategoryTheory.MonoidalCategory

open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal

/-- The two vertical maps from morphisms out of the unit to global sections are bijective. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_pullbackSection_eq
    {X Y : Scheme.{u}} (F : X ⟶ Y) (M : Y.Modules)
    (hsurj : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction F).unit.app M).app ⊤).hom)
    (t' : 𝟙_ X.Modules ⟶ (Scheme.Modules.pullback F).obj M) :
    ∃ s : 𝟙_ Y.Modules ⟶ M, Scheme.Modules.pullbackUnitHom F s = t' := by
  let src := (Scheme.Modules.unitHomEquivTop M).symm
  let dst := (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback F).obj M)).symm
  obtain ⟨a, ha⟩ := hsurj (dst t')
  obtain ⟨s, hs⟩ := src.surjective a
  refine ⟨s, dst.injective ?_⟩
  have natural : dst (Scheme.Modules.pullbackUnitHom F s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction F).unit.app M).app ⊤).hom (src s) :=
    ZeroSchemeBC.pullbackSection_app F s ⊤
  rw [natural, hs]
  exact ha

theorem pole_cohomology_base_change
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (m : ℕ) (hm : 2 * g ≤ m + 1) (𝒱 : C.TwoAffineOpenCover) :
    let M := (ε.val.ker ^ m).invModule
    Module.Finite R (𝒱.sectionsOf c M).H0 ∧ Module.Projective R (𝒱.sectionsOf c M).H0 ∧
    (∀ (A : Type u) [CommRing A] [Algebra R A],
      Function.Bijective (TwoChartCech.kerBaseChangeHom (𝒱.sectionsOf c M).cechDiff A)) ∧
    (∀ (A : Type u) [CommRing A] [Algebra R A], Function.Surjective (algebraMap R A) →
      Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction
        (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤).hom) := by
  intro M
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have inv : Scheme.Modules.IsInvertible M :=
    ((Scheme.Hom.isInvertible_ker_of_comp_eq_id
      (p := c) ε.val ε.property).pow m).isInvertible_invModule
  apply 𝒱.bijective_kerBaseChangeHom_and_surjective_unit_app_of_subsingleton_H1 c M
    inv.exists_trivialization
  intro K _ _
  exact (subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker
    R c ε g hg m hm 𝒱 K).1

theorem surjective_unit_app_top_invModule_pow_ker
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (m : ℕ) (hm : 2 * g ≤ m + 1) (𝒱 : C.TwoAffineOpenCover)
    (A : Type u) [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A)) :
    Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction
          (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A))).unit.app ((ε.val.ker ^
            m).invModule)).app ⊤).hom := by
  exact (pole_cohomology_base_change R c ε g hg m hm 𝒱).2.2.2 A hA

end AlgebraicGeometry.SmoothProperCurve
