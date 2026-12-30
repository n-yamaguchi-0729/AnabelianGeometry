/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.SplittingCover
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraph
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.ProdKerGraphComapMapOnProdOver
public import Nyll.AlgebraicCurves.RelativeDivisors.SameDivisorScheme

/-! # The sum morphism as the ordering cover of the universal family -/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem IsUniversal.exists_sumMap
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {r : ℕ} {Y : Scheme.{u}} {y : Y ⟶ S} {Duniv : RelEffCartierDiv f r y}
    (hU : Duniv.IsUniversal) :
    ∃ (σ : fibrePowOver f r ⟶ Y) (hσ : σ ≫ y = fibrePowOver.toBase f r),
      Duniv.I.comap (mapOnProdOver f σ hσ) = fibrePowOver.tautIdeal f r ∧
      IsFinite σ ∧ Flat σ ∧ LocallyOfFinitePresentation σ ∧ Surjective σ ∧
      ∀ x : Y, σ.finrank x = r.factorial := by
  obtain ⟨E, hE⟩ := exists_I_eq_prodKerGraph (fibrePowOver.proj f r) (fibrePowOver.proj_comp f r)
  obtain ⟨P, p, t, finite, flat, fp, surj, rank, eq, lifts⟩ :=
    exists_orderingCover Duniv (E := E) hE
  let σ := hU.lift E
  have classify : Duniv.evaluateFamily σ = E.evaluateFamily (𝟙 _) := by
    change Duniv.evaluateFamily σ = (functor f r).map (𝟙 _).op ⟨_, E⟩
    rw [op_id, CategoryTheory.Functor.map_id]
    change Duniv.evaluateFamily σ = ⟨_, E⟩
    exact (hU.homEquiv _).apply_symm_apply ⟨_, E⟩
  obtain ⟨a, ⟨ap, atId⟩, _⟩ := lifts σ (𝟙 _) classify
  have tp : t ≫ σ = p := by
    apply (isUniversal_iff_bijective.mp hU P).injective
    rw [evaluateFamily_comp, classify, eq, ← evaluateFamily_comp, Category.comp_id]
  have ta : t ≫ a = 𝟙 P :=
    (lifts p t eq).unique (y₁ := t ≫ a) (y₂ := 𝟙 P)
      ⟨by rw [Category.assoc, ap, tp], by rw [Category.assoc, atId, Category.comp_id]⟩
      ⟨Category.id_comp _, Category.id_comp _⟩
  have : IsIso a := ⟨⟨t, atId, ta⟩⟩
  refine ⟨σ, hU.lift_comp E, (hU.pullsBackOver_lift E).trans hE, ?_⟩
  rw [← ap]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun x => (congrFun (Scheme.Hom.finrank_comp_left_of_isIso a p) x).trans (rank x)⟩

end AlgebraicGeometry.RelEffCartierDiv
