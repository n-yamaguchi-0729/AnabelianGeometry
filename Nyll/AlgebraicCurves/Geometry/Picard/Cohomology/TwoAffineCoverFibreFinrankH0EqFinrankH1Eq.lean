/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverSectionsOfBaseChangeEquiv
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0SectionsOfBaseChangeEqSubsingletonH1Iff
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-!
# Relative Picard varieties and fibre cohomology

Transport two-affine fibre covers through field extension while preserving the dimensions of their
two cohomology groups.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped TensorProduct

namespace AlgebraicGeometry.RelPicard

/-- One pulled-back cover works for the fibre cohomology of every invertible module. -/
theorem exists_twoAffineOpenCover_fibre_cohomologyBaseChange
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover) (K : Type u) [Field K] [Algebra k K] :
    let g := Scheme.TwoAffineOpenCover.specMap k K
    ∃ 𝒲' : (pullback (pullback.snd c t) (g ≫ s)).TwoAffineOpenCover,
      ∀ (F : (pullback c t).Modules), Scheme.Modules.IsInvertible F →
        let S := 𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)
        let S' := 𝒲'.sectionsOf (fibreAt c t (g ≫ s)) (fibreModule c t (g ≫ s) F)
        Nonempty (K ⊗[k] S.H0 ≃ₗ[K] S'.H0) ∧ Nonempty (K ⊗[k] S.H1 ≃ₗ[K] S'.H1) := by
  let g := Scheme.TwoAffineOpenCover.specMap k K
  let y := fibreAt c t s
  obtain ⟨φ, hφ, -, hmodule⟩ := Scheme.Modules.exists_iso_pullback_of_isPullback
    (pullback.snd c t) y (pullback.fst (pullback.snd c t) s) s
    (IsPullback.of_hasPullback (pullback.snd c t) s) g
  let V := 𝒲.pullback y K
  let U := SheafOfModules.unit (pullback y g).ringCatSheaf
  obtain ⟨W, hW0, hW1, -, -⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t (g ≫ s)) (pullback.snd y g) φ hφ V U
    ((Scheme.Modules.pullback φ.hom).obj U) (Iso.refl _)
  refine ⟨W, fun F hF => ?_⟩
  have hM : Scheme.Modules.IsInvertible (fibreModule c t s F) := hF.pullback _
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := Scheme.TwoAffineOpenCover.nonempty_sectionsOf_cohomologyBaseChange
    y 𝒲 (fibreModule c t s F) hM.exists_trivialization K
  obtain ⟨e⟩ := hmodule F
  obtain ⟨W', hW'0, hW'1, ⟨f0⟩, ⟨f1⟩⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t (g ≫ s)) (pullback.snd y g) φ hφ V _ _ e
  obtain rfl : W' = W := Scheme.TwoAffineOpenCover.cover_ext (hW'0.trans hW0.symm)
    (hW'1.trans hW1.symm)
  exact ⟨⟨e0.trans f0.symm⟩, ⟨e1.trans f1.symm⟩⟩

end AlgebraicGeometry.RelPicard

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs
namespace Exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.RelPicard
open _root_.NeronModelInfra

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
namespace RelPicard
open _root_.AlgebraicGeometry.RelPicard
namespace ChiExt
open _root_.AlgebraicGeometry.RelPicard
open _root_.AlgebraicGeometry

open TensorProduct

theorem main
    {k : Type u} [Field k] {k' : Type u} [Field k'] [Algebra k k']
    {P0 P1 P01 : Type u} [AddCommGroup P0] [Module k P0] [AddCommGroup P1] [Module k P1]
      [AddCommGroup P01] [Module k P01]
    (r0 : P0 →ₗ[k] P01) (r1 : P1 →ₗ[k] P01)
    {Q0 Q1 Q01 : Type u} [AddCommGroup Q0] [Module k' Q0] [AddCommGroup Q1] [Module k' Q1]
      [AddCommGroup Q01] [Module k' Q01]
    (s0 : Q0 →ₗ[k'] Q01) (s1 : Q1 →ₗ[k'] Q01)
    (e0 : k' ⊗[k] P0 ≃ₗ[k'] Q0) (e1 : k' ⊗[k] P1 ≃ₗ[k'] Q1) (e01 : k' ⊗[k] P01 ≃ₗ[k'] Q01)
    (h0 : ∀ x, e01 ((r0.baseChange k') x) = s0 (e0 x)) (h1 : ∀ x, e01 ((r1.baseChange k') x) =
      s1 (e1 x)) :
    Module.finrank k' (LinearMap.ker ((-s0).coprod s1)) = Module.finrank k (LinearMap.ker
      ((-r0).coprod r1)) ∧
      Module.finrank k' (Q01 ⧸ LinearMap.range ((-s0).coprod s1)) =
        Module.finrank k (P01 ⧸ LinearMap.range ((-r0).coprod r1)) := by
  obtain ⟨⟨eKer⟩, ⟨eCoker⟩⟩ :=
    TwoChartCech.nonempty_kernel_cokernelEquiv_of_fieldBaseChange r0 r1 s0 s1 e0 e1 e01 h0 h1
  exact ⟨eKer.finrank_eq.symm.trans Module.finrank_baseChange,
    eCoker.finrank_eq.symm.trans Module.finrank_baseChange⟩

theorem finrank_H0_eq_and_finrank_H1_eq_baseChange
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (𝒱 :
      X.TwoAffineOpenCover)
    (M : X.Modules)
    (hM : ∀ p : X, ∃ U : X.Opens, p ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (k' : Type u) [Field k'] [Algebra k k'] :
    Module.finrank k'
        ((𝒱.pullback x k').sectionsOf (pullback.snd x (Scheme.TwoAffineOpenCover.specMap k k'))
          ((Scheme.Modules.pullback (pullback.fst x (Scheme.TwoAffineOpenCover.specMap k
            k'))).obj M)).H0 =
      Module.finrank k (𝒱.sectionsOf x M).H0 ∧
    Module.finrank k'
        ((𝒱.pullback x k').sectionsOf (pullback.snd x (Scheme.TwoAffineOpenCover.specMap k k'))
          ((Scheme.Modules.pullback (pullback.fst x (Scheme.TwoAffineOpenCover.specMap k
            k'))).obj M)).H1 =
      Module.finrank k (𝒱.sectionsOf x M).H1 := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ :=
    Scheme.TwoAffineOpenCover.nonempty_sectionsOf_cohomologyBaseChange x 𝒱 M hM k'
  exact ⟨e0.finrank_eq.symm.trans Module.finrank_baseChange,
    e1.finrank_eq.symm.trans Module.finrank_baseChange⟩

end AlgebraicGeometry.RelPicard.ChiExt

open AlgebraicGeometry.RelPicard.ChiExt

theorem
  _root_.AlgebraicGeometry.RelPicard.exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover) (K : Type u) [Field K] [Algebra k K] :
    ∃ 𝒲' : (pullback (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫
      s)).TwoAffineOpenCover,
      ∀ (F : (pullback c t).Modules), Scheme.Modules.IsInvertible F →
        Module.finrank K (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
            (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H0 =
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 ∧
        Module.finrank K (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
            (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H1 =
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 := by
  obtain ⟨W, hW⟩ := exists_twoAffineOpenCover_fibre_cohomologyBaseChange c t s 𝒲 K
  refine ⟨W, fun F hF => ?_⟩
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := hW F hF
  exact ⟨e0.finrank_eq.symm.trans Module.finrank_baseChange,
    e1.finrank_eq.symm.trans Module.finrank_baseChange⟩
end Exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq
end JacobianVarieties.Picard.Proofs
end ProofImplementation
