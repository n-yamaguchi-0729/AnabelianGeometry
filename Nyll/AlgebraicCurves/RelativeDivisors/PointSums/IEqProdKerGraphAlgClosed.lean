/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.SplittingCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.ProdKerGraphComapMapOnProdOver
public import Nyll.SchemeTheory.LocalGeometry.RationalSectionFieldPoints

/-! # Splitting a divisor over an algebraically closed field -/

@[expose] public section

open CategoryTheory Stacks.Hilbert

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem exists_I_eq_prodKerGraph_of_isAlgClosed
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {k : Type u} [Field k] [IsAlgClosed k] {x : Spec (CommRingCat.of k) ⟶ S}
    {r : ℕ} (D : RelEffCartierDiv f r x) :
    ∃ (a : Fin r → (Spec (CommRingCat.of k) ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = x),
      D.I = prodKerGraph f a ha := by
  obtain ⟨P, g, p, hp, b, hb, finite, _, _, surj, _, split, _⟩ := D.exists_split
  have : Nonempty P := by
    obtain ⟨z, _⟩ := p.surjective (IsLocalRing.closedPoint k)
    exact ⟨z⟩
  obtain ⟨s, hs⟩ := exists_rationalSection_of_nonempty p
  have over : s ≫ g = x := by rw [← hp, ← Category.assoc, hs, Category.id_comp]
  let i : Over.mk x ⟶ Over.mk g := Over.homMk s over
  let q : Over.mk g ⟶ Over.mk x := Over.homMk p hp
  have iq : i ≫ q = 𝟙 _ := Over.OverMorphism.ext hs
  have retract : mapOnProdOver f s over ≫ mapOnProdOver f p hp = 𝟙 _ := by
    change familyBaseChangeMap (Over.mk f) i ≫ familyBaseChangeMap (Over.mk f) q = _
    rw [← familyBaseChangeMap_comp, iq, familyBaseChangeMap_id]
    rfl
  have sectionEq := congrArg (fun I : (Limits.pullback f g).IdealSheafData =>
    I.comap (mapOnProdOver f s over)) split
  change (D.I.comap (mapOnProdOver f p hp)).comap _ = (prodKerGraph f b hb).comap _ at sectionEq
  rw [← Scheme.IdealSheafData.comap_comp, retract, Scheme.IdealSheafData.comap_id] at sectionEq
  exact ⟨_, _, sectionEq.trans (prodKerGraph_comap_mapOnProdOver b hb s over)⟩

end AlgebraicGeometry.RelEffCartierDiv
