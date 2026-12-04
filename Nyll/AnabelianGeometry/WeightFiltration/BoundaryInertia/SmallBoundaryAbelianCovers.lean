/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryAbelianization
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization

/-! # Finite abelian covers of a point complement -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicCurve NeronModelInfra
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

/-- If at most one point is omitted, a finite abelian Galois cover extends
to the proper curve. The extension preserves the geometric fibre point
and the complete deck-group labels of the original cover. -/
theorem exists_compactification_abelianCover_of_boundaryCard_le_one
    {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (M : CurveModel k F) (ε : SchemeHomOver (𝟙 (Spec (.of k))) M.toBase)
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hb : Nat.card (M.openBoundaryPlaces j) ≤ 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)
    (W : FiniteEtale U) (hW : IsGalois W) (w : (fiber x).obj W)
    (D : Type) [CommGroup D] [Finite D] (d : (Aut W)ᵐᵒᵖ ≃* D) :
    ∃ (V : FiniteEtale M.C) (hV : IsGalois V)
      (v : (fiber (x ≫ j)).obj V) (e : (Aut V)ᵐᵒᵖ ≃* (Aut W)ᵐᵒᵖ),
      e.toMonoidHom.comp ((finiteEtaleGaloisCoverQuotientMonoidHom (x ≫ j) V hV v).comp
        (fundamentalGroupHom j x).toMonoidHom) =
          finiteEtaleGaloisCoverQuotientMonoidHom x W hW w ∧
      ∃ i : W ≅ (pullback j).obj V,
        pointedPullbackFiberEquiv j x (x ≫ j) rfl V ((fiber x).map i.hom w) = v := by
  let : TopologicalSpace (Aut W)ᵐᵒᵖ := ⊥
  let : DiscreteTopology (Aut W)ᵐᵒᵖ := ⟨rfl⟩
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let dₜ : (Aut W)ᵐᵒᵖ →ₜ* D := ⟨d.toMonoidHom, continuous_of_discreteTopology⟩
  let q := finiteEtaleGaloisCoverQuotientHom x W hW w
  let h := fundamentalGroupHom j x
  let χ := dₜ.comp q
  have hχ : Function.Surjective χ :=
    d.surjective.comp (finiteEtaleGaloisCoverQuotientMonoidHom_surjective x W hW w)
  obtain ⟨E, hE⟩ := exists_compactificationAbelianEquiv_of_boundaryCard_le_one M ε j hj hb x
  let a := TopologicalAbelianization.lift χ
  let ψ := (a.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm)).comp
    (TopologicalAbelianization.mkₜ (π₁ᵉᵗ(x ≫ j)))
  have hψ (g : π₁ᵉᵗ(x)) : ψ (h g) = χ g := by
    change a (E.symm (TopologicalAbelianization.mk _ (h g))) = _
    rw [← TopologicalAbelianization.map_apply_mk, ← hE, E.symm_apply_apply]
    exact TopologicalAbelianization.lift_apply_mk χ g
  have hψsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨g, hg⟩ := hχ z
    exact ⟨h g, (hψ g).trans hg⟩
  obtain ⟨V, hV, v, eV, heV⟩ := exists_galoisCover_quotient_mulEquiv (x ≫ j) D ψ hψsurj
  have he : (eV.trans d.symm).toMonoidHom.comp
      ((finiteEtaleGaloisCoverQuotientMonoidHom (x ≫ j) V hV v).comp h.toMonoidHom) =
        finiteEtaleGaloisCoverQuotientMonoidHom x W hW w := by
    ext g
    apply d.injective
    change d (d.symm (eV (finiteEtaleGaloisCoverQuotientMonoidHom (x ≫ j) V hV v (h g)))) = χ g
    rw [d.apply_symm_apply]
    exact (DFunLike.congr_fun heV (h g)).trans (hψ g)
  exact ⟨V, hV, v, eV.trans d.symm, he,
    exists_pointedPullbackCoverIso_of_quotientLabels j x W hW w V hV v (eV.trans d.symm) he⟩

end AnabelianGeometry.WeightFiltration
