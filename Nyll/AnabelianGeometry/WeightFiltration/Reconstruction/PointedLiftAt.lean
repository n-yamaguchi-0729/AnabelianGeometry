/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueSectionLiftIso

/-! # A lifting property attached to a coefficient map -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- Lifting of isomorphisms carrying the specified mark, after the given
coefficient specialization and with respect to its given residue map. -/
@[expose] def PointedLiftAt
    {S A B C D : Scheme} (s : S ⟶ A) (r : A ⟶ B) (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (n : B ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _) : Prop :=
  OnePointResidueIsomorphismsLift s (pullback.snd c r) (pullback.snd d r)
    (baseChangeBoundarySection c r m hm) (baseChangeBoundarySection d r n hn)
    (baseChangeBoundarySection_snd c r m hm) (baseChangeBoundarySection_snd d r n hn)

/-- Cartesian models with exactly the chosen sections may be used to
establish the lifting property at a coefficient point. -/
theorem PointedLiftAt.of_cartesian
    {S A B C D C' D' : Scheme} {s : S ⟶ A} {r : A ⟶ B}
    {c : C ⟶ B} {d : D ⟶ B} {c' : C' ⟶ A} {d' : D' ⟶ A}
    {m : B ⟶ C} {n : B ⟶ D} {m' : A ⟶ C'} {n' : A ⟶ D'}
    {hm : m ≫ c = 𝟙 _} {hn : n ≫ d = 𝟙 _} {hm' : m' ≫ c' = 𝟙 _} {hn' : n' ≫ d' = 𝟙 _}
    {u : C' ⟶ C} {v : D' ⟶ D} (hc : IsPullback u c' c r) (hd : IsPullback v d' d r)
    (hu : m' ≫ u = r ≫ m) (hv : n' ≫ v = r ≫ n)
    (h : OnePointResidueIsomorphismsLift s c' d' m' n' hm' hn') :
    PointedLiftAt s r c d m n hm hn := by
  refine h.of_iso hc.isoPullback hd.isoPullback hc.isoPullback_hom_snd hd.isoPullback_hom_snd
    (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, hc.isoPullback_hom_fst, hu, baseChangeBoundarySection_fst]
  · rw [Category.assoc, hc.isoPullback_hom_snd, hm', baseChangeBoundarySection_snd]
  · rw [Category.assoc, hd.isoPullback_hom_fst, hv, baseChangeBoundarySection_fst]
  · rw [Category.assoc, hd.isoPullback_hom_snd, hn', baseChangeBoundarySection_snd]

/-- An intermediate coefficient enlargement does not affect the final
lifting property, nor require the same enlargement for another mark. -/
theorem PointedLiftAt.of_baseChange
    {S A B R C D : Scheme} {s : S ⟶ A} {q : A ⟶ R} {r : R ⟶ B} {a : A ⟶ B}
    {c : C ⟶ B} {d : D ⟶ B} {m : B ⟶ C} {n : B ⟶ D} {hm : m ≫ c = 𝟙 _} {hn : n ≫ d = 𝟙 _}
    (ha : q ≫ r = a)
    (h : PointedLiftAt s q (pullback.snd c r) (pullback.snd d r)
      (baseChangeBoundarySection c r m hm) (baseChangeBoundarySection d r n hn)
      (baseChangeBoundarySection_snd c r m hm) (baseChangeBoundarySection_snd d r n hn)) :
    PointedLiftAt s a c d m n hm hn := by
  subst a
  have hc := (IsPullback.of_hasPullback (pullback.snd c r) q).paste_horiz
    (IsPullback.of_hasPullback c r)
  have hd := (IsPullback.of_hasPullback (pullback.snd d r) q).paste_horiz
    (IsPullback.of_hasPullback d r)
  refine PointedLiftAt.of_cartesian hc hd ?_ ?_ h
  · rw [← Category.assoc, baseChangeBoundarySection_fst, Category.assoc,
      baseChangeBoundarySection_fst, Category.assoc]
  · rw [← Category.assoc, baseChangeBoundarySection_fst, Category.assoc,
      baseChangeBoundarySection_fst, Category.assoc]

end AnabelianGeometry.WeightFiltration
