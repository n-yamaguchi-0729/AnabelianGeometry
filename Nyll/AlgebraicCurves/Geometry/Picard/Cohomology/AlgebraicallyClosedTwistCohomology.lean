/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.SubsingletonH1FinrankH0SectionsOfTensorInvModulePowKer
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Transport of a twisted family to the geometric fibre -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open AlgebraicCurve hiding genus

namespace AlgebraicGeometry.RelPicard

section Comparison

variable {R : Type u} [CommRing R] {C T : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} {t : T ⟶ Spec (.of R)} (M : RigidifiedLineBundle c ε t)
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ T)

/-- The line bundle on the direct base change at a field-valued point. -/
noncomputable abbrev atPoint :=
  M.pullbackAlong (⟨s, rfl⟩ : SchemeHomOver (s ≫ t) t)

theorem atPoint_algEquivZero [IsAlgClosed k] (h : FibrewiseAlgEquivZero M) :
    IsAlgEquivZero (pullback.snd c (s ≫ t)) (atPoint M s).L :=
  IsAlgEquivZero.of_iso
    (Scheme.Modules.isoPullbackInvOfIso (fibreIso c t s (s ≫ t) rfl)
      (fibreModuleIso c t s (s ≫ t) rfl M.L)).symm
    ((h k s).pullback _ (fibreIso_inv_fibreAt c t s (s ≫ t) rfl))

/-- Transport the chosen cover once, keeping any additional line-bundle factor. -/
theorem atPoint_tensor (N : (pullback c t).Modules) (P : (pullback c (s ≫ t)).Modules)
    (i : (Scheme.Modules.pullback
      (baseChangeSnd c (⟨s, rfl⟩ : SchemeHomOver (s ≫ t) t))).obj N ≅ P)
    (W : (pullback (pullback.snd c t) s).TwoAffineOpenCover) :
    ∃ V : (pullback c (s ≫ t)).TwoAffineOpenCover,
      let A := V.sectionsOf (pullback.snd c (s ≫ t)) ((atPoint M s).L ⊗ P)
      let B := W.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ N))
      Nonempty (A.H0 ≃ₗ[k] B.H0) ∧ Nonempty (A.H1 ≃ₗ[k] B.H1) := by
  let φ := fibreIso c t s (s ≫ t) rfl
  let e : fibreModule c t s (M.L ⊗ N) ≅
      (Scheme.Modules.pullback φ.hom).obj ((atPoint M s).L ⊗ P) :=
    fibreModuleIso c t s (s ≫ t) rfl _ ≪≫
      (Scheme.Modules.pullback φ.hom).mapIso
        (Scheme.Modules.pullbackTensorObjIso _ M.L N ≪≫ whiskerLeftIso _ i)
  obtain ⟨V, _, _, both⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (pullback.snd c (s ≫ t)) (fibreAt c t s) φ.symm (fibreIso_inv_fibreAt c t s (s ≫ t) rfl)
    W _ _ (Scheme.Modules.isoPullbackInvOfIso φ e)
  exact ⟨V, both⟩

end Comparison

theorem
    subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero_of_isAlgClosed
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
        (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
          r))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t
            r))).H0 =
          r + 1 - g := by
  intro k _ _ s W
  obtain ⟨i⟩ := nonempty_pullback_sectionTwist_iso R c ε
    (⟨s, rfl⟩ : SchemeHomOver (s ≫ t) t) r
  obtain ⟨V, ⟨e₀⟩, ⟨e₁⟩⟩ := atPoint_tensor M s _ _ i W
  obtain ⟨zero, rank⟩ :=
    subsingleton_H1_and_finrank_H0_sectionsOf_tensor_invModule_pow_ker_of_isAlgEquivZero
      k (pullback.snd c (s ≫ t)) g (hg k (s ≫ t)) (rigSection c (s ≫ t) ε)
      (pullback.lift_snd _ _ _) _ (atPoint M s).isInvertible (atPoint_algEquivZero M s hM) r hr V
  exact ⟨@Equiv.subsingleton _ _ e₁.symm.toEquiv zero, e₀.finrank_eq.symm.trans rank⟩

end AlgebraicGeometry.RelPicard
