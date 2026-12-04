/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryCharacters
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization

/-!
# Extension of the specified cyclic cover across a small boundary

The actual character extension and the existing pointed Galois-cover correspondence identify
the specified source cover with the pullback of an actual proper etale cover. No unramified
compactification hypothesis is imposed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

/-- A specified invertible cyclic Galois cover extends to an actual etale cover of the
compactification when the boundary has at most one point, in arbitrary characteristic. -/
theorem exists_compactificationCover_of_boundaryCard_le_one
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hb : Nat.card (M.openBoundaryPlaces j) ≤ 1)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) (hW : IsGalois W) (w : (FiniteEtale.fiber xi).obj W)
    (eW : (Aut W)ᵐᵒᵖ ≃* Multiplicative (Additive (rootsOfUnity (n : ℕ) K))) :
    ∃ (V : FiniteEtale M.C) (_ : IsGalois V)
      (v : (FiniteEtale.fiber (xi ≫ j)).obj V)
      (i : W ≅ (FiniteEtale.pullback j).obj V),
      FiniteEtale.pointedPullbackFiberEquiv j xi (xi ≫ j) rfl V
        ((FiniteEtale.fiber xi).map i.hom w) = v := by
  let : IsGalois W := hW
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
  let : TopologicalSpace (Multiplicative C) := ⊥
  let : DiscreteTopology (Multiplicative C) := ⟨rfl⟩
  let : TopologicalSpace (Aut W)ᵐᵒᵖ := ⊥
  let : DiscreteTopology (Aut W)ᵐᵒᵖ := ⟨rfl⟩
  let qW := finiteEtaleGaloisCoverQuotientHom xi W hW w
  let e : (Aut W)ᵐᵒᵖ →ₜ* Multiplicative C :=
    { eW.toMonoidHom with continuous_toFun := continuous_of_discreteTopology }
  let χ := e.comp qW
  have hχ : Function.Surjective χ := eW.surjective.comp
    (finiteEtaleGaloisCoverQuotientMonoidHom_surjective xi W hW w)
  obtain ⟨ψ, hψ, _⟩ := existsUnique_compactificationCharacter_of_boundaryCard_le_one
    M ε j hj hb n hn xi χ
  have hψsurj : Function.Surjective ψ := by
    intro c
    obtain ⟨g, hg⟩ := hχ c
    refine ⟨FiniteEtale.fundamentalGroupHom j xi g, ?_⟩
    exact (DFunLike.congr_fun hψ g).trans hg
  obtain ⟨V, hV, v, eV, heV⟩ := FiniteEtale.exists_galoisCover_quotient_mulEquiv
    (xi ≫ j) (Multiplicative C) ψ hψsurj
  have hcomp : (eV.trans eW.symm).toMonoidHom.comp
      ((finiteEtaleGaloisCoverQuotientMonoidHom (xi ≫ j) V hV v).comp
        (FiniteEtale.fundamentalGroupHom j xi).toMonoidHom) =
      finiteEtaleGaloisCoverQuotientMonoidHom xi W hW w := by
    ext g
    apply eW.injective
    change eW (eW.symm (eV _)) = eW (qW g)
    rw [eW.apply_symm_apply]
    exact (DFunLike.congr_fun heV (FiniteEtale.fundamentalGroupHom j xi g)).trans
      (DFunLike.congr_fun hψ g)
  obtain ⟨i, hi⟩ := FiniteEtale.exists_pointedPullbackCoverIso_of_quotientLabels
    j xi W hW w V hV v (eV.trans eW.symm) hcomp
  exact ⟨V, hV, v, i, hi⟩

end AnabelianGeometry.WeightFiltration
