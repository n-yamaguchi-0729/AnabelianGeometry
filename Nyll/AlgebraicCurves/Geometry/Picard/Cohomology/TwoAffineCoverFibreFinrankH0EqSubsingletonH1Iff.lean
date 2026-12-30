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
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0SectionsOfBaseChangeEqSubsingletonH1Iff
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreFinrankH0EqFinrankH1Eq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Mathlib.Util.WithWeakNamespace

/-!
# Relative Picard varieties and fibre cohomology

Compare fibre zeroth cohomology and vanishing of first cohomology after extending the residue
field.
-/

public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs
namespace Exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
  NeronModelInfra

open Exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff in
with_weak_namespace _root_.AlgebraicGeometry.RelPicard
theorem exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (F : (pullback c t).Modules)
    (hF : Scheme.Modules.IsInvertible F)
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover) (K : Type u) [Field K] [Algebra k K] :
    ∃ 𝒲' : (pullback (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫
      s)).TwoAffineOpenCover,
      Module.finrank K (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
        (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H0 =
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 ∧
      (Subsingleton (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
        (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H1 ↔
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1) := by
  obtain ⟨W, hW⟩ := exists_twoAffineOpenCover_fibre_cohomologyBaseChange c t s 𝒲 K
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := hW F hF
  exact ⟨W, e0.finrank_eq.symm.trans Module.finrank_baseChange,
    e1.toEquiv.subsingleton_congr.symm.trans
      (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k K)⟩
end Exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_subsingleton_H1_iff
end JacobianVarieties.Picard.Proofs
end ProofImplementation

namespace AlgebraicGeometry.RelPicard

open CategoryTheory CategoryTheory.Limits

universe u

/-- Reflect vanishing through the scalar extension on first cohomology. -/
theorem subsingleton_H1_fibre_of_subsingleton_H1_fibre_extension
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : (pullback c t).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (K : Type u) [Field K] [Algebra k K]
    (hK : ∀ 𝒲' :
      (pullback (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s)).TwoAffineOpenCover,
      Subsingleton (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
        (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) M)).H1) :
    ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 := by
  intro V
  obtain ⟨W, compare⟩ := exists_twoAffineOpenCover_fibre_cohomologyBaseChange c t s V K
  obtain ⟨e⟩ := (compare M hM).2
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k K).mp
    (e.toEquiv.subsingleton_congr.mpr (hK W))

end AlgebraicGeometry.RelPicard
