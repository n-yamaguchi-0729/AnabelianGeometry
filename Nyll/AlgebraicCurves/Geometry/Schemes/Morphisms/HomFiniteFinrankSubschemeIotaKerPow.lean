/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.Picard.DivisorDegreeSum

/-! # Degree of the successive thickenings of a section

The image has rank one because its structure morphism is invertible.
Add a copy of the section at each step using Stacks Tag 0B9E.
-/

@[expose] public section

open CategoryTheory Stacks.Morphisms

universe u

namespace AlgebraicGeometry.Scheme.Hom

private theorem rank_power_of_rank_one {X T : Scheme.{u}} (p : X ⟶ T)
    [SmoothOfRelativeDimension 1 p] (I : X.IdealSheafData)
    [IsFiniteLocallyFreeOfRank (I.subschemeι ≫ p) 1] (r : ℕ) :
    IsFiniteLocallyFreeOfRank ((I ^ r).subschemeι ≫ p) r := by
  induction r with
  | zero =>
    rw [pow_zero, IdealSheafData.one_eq_top]
    exact (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq _ 0).mpr
      (finrank_eq_zero_of_isEmpty _)
  | succ r ih =>
    rw [pow_succ]
    exact isFiniteLocallyFreeOfRank_mul p (I ^ r) I r 1

theorem isFinite_and_finrank_subschemeIota_ker_pow_of_comp_eq_id
    {X T : Scheme.{u}} {p : X ⟶ T} [IsSeparated p] [SmoothOfRelativeDimension 1 p]
    (σ : T ⟶ X) (hσ : σ ≫ p = 𝟙 T) (r : ℕ) :
    IsFinite ((σ.ker ^ r).subschemeι ≫ p) ∧
      (∀ t : T, ((σ.ker ^ r).subschemeι ≫ p).finrank t = r) ∧
      Flat ((σ.ker ^ r).subschemeι ≫ p) ∧
      LocallyOfFinitePresentation ((σ.ker ^ r).subschemeι ≫ p) := by
  have : IsClosedImmersion (σ ≫ p) := by rw [hσ]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ p
  have : IsIso (σ.toImage ≫ (σ.ker.subschemeι ≫ p)) := by
    change IsIso (σ.toImage ≫ σ.imageι ≫ p)
    rw [← Category.assoc, σ.toImage_imageι, hσ]
    infer_instance
  have : IsIso (σ.ker.subschemeι ≫ p) := IsIso.of_isIso_comp_left σ.toImage _
  have : IsFiniteLocallyFreeOfRank (σ.ker.subschemeι ≫ p) 1 :=
    isFiniteLocallyFreeOfRank_one_of_isIso _
  have rank := rank_power_of_rank_one p σ.ker r
  let q := (σ.ker ^ r).subschemeι ≫ p
  obtain ⟨fin, flat, fp⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation q).mp
      (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q r)
  exact ⟨fin, (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq q r).mp rank, flat, fp⟩

end AlgebraicGeometry.Scheme.Hom
