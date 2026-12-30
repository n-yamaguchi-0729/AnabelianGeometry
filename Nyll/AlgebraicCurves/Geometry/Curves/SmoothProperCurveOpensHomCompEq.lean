/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Models.Construction.NormalCurve
import Nyll.AlgebraicCurves.Models.Construction.SmoothOpenCompactification
import Nyll.SchemeTheory.Morphisms.AffineCompactification
import Nyll.SchemeTheory.LocalGeometry.Points
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # Lifting rational points of an affine curve to a smooth compactification -/

@[expose] public section

open CategoryTheory AlgebraicCurve

universe u

namespace AlgebraicGeometry

theorem exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated y] [LocallyOfFiniteType y] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : ringKrullDim A = 1) (φ : Spec (CommRingCat.of A) ⟶ Y)
    (hφ : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) (_ : IsProper c)
      (_ : SmoothOfRelativeDimension 1 c) (_ : IsIntegral C) (U : C.Opens)
      (ψ : (U : Scheme.{u}) ⟶ Y), ψ ≫ y = U.ι ≫ c ∧
      ∀ a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A),
        a ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _ →
        ∃ p : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ ∧ p ≫ ψ = a ≫ φ := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨X, ν, integral, normal, finite, surj, _, _⟩ :=
    exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k f
  have : Surjective ν := ⟨surj⟩
  have : IsNormal X := ⟨fun _ => inferInstance, normal⟩
  have dim : topologicalKrullDim X = 1 :=
    (topologicalKrullDim_eq_of_isIntegralHom_of_surjective ν).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans hA)
  have : SmoothOfRelativeDimension 1 (ν ≫ f) := smooth_curve_of_normal _ dim
  let _ := (baseToFunctionField (ν ≫ f)).toAlgebra
  obtain ⟨M, j, immersion, hj, _⟩ := exists_curveModel_openImmersion_of_smooth_curve k (ν ≫ f)
  let ψ := j.isoOpensRange.inv ≫ ν ≫ φ
  refine ⟨M.C, M.toBase, M.isProper, M.smooth, M.isIntegral, j.opensRange, ψ, ?_, ?_⟩
  · unfold ψ
    rw [Category.assoc, Category.assoc, hφ]
    exact (congrArg (j.isoOpensRange.inv ≫ ·) hj.symm).trans
      (
      j.isoOpensRange_inv_comp_assoc M.toBase)
  · intro a ha
    obtain ⟨b, hb⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed ν a
    refine ⟨b ≫ j.isoOpensRange.hom, ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc j.isoOpensRange.hom, j.isoOpensRange_hom_ι,
        hj, ← Category.assoc, hb]
      exact ha
    · unfold ψ
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hb]

end AlgebraicGeometry
