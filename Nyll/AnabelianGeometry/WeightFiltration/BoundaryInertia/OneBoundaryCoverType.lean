/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryCovers
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.UnramifiedBoundaryNumerics
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCoverNumerics

/-!
# The finite-coefficient type test for the specified one-boundary cover

The actual proper-cover extension supplies the compactification, the boundary-preimage
equality and the degree of the original cover. The only input about the cyclic cover is its
actual deck-group label.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open CategoryTheory Limits

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A specified cover which is the pullback of a proper etale cover satisfies the
one-boundary type formula, with its original geometric fiber degree. -/
theorem one_boundary_pullback_cover_type_test_of_isUnit
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    (W : FiniteEtale X) [IsGalois W]
    (V : FiniteEtale M.C) [IsGalois V]
    (i : W ≅ (FiniteEtale.pullback j).obj V)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) (xiW : Spec (.of Ω) ⟶ W.left)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) (hn₁ : 1 < (n : ℕ)) :
    Nat.log (n : ℕ) (Nat.card (Sheaf.H.{0}
      ((constantSheaf W.left.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))) 1)) =
      1 + Nat.card ((FiniteEtale.fiber xi).obj W) * (2 * genusFF K F - 1) := by
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral M.C := IsNormalIntegral.of_stalks M.C
    (fun x => (Smooth.isDomain_and_isIntegrallyClosed_stalk M.toBase x).2)
  have : IsNormalIntegral X := IsNormalIntegral.of_isOpenImmersion j
  have : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace
    (show W.left ⟶ X from W.hom)
  have : IsIntegral V.left := isIntegral_left_of_isConnected_finiteEtale V
  let : Algebra K V.left.functionField :=
    (baseToFunctionField (show V.left ⟶ Spec (.of K) from V.hom ≫ M.toBase)).toAlgebra
  obtain ⟨hC, hFT, N, t, ht, _⟩ := exists_curveModel_of_connected_finiteEtale M V
  let d : N.C ⟶ M.C := t.hom ≫ V.hom
  have hd : d ≫ M.toBase = N.toBase := (Category.assoc _ _ _).trans ht
  have : IsFiniteEtale t.hom := ⟨⟩
  have : IsFiniteEtale d := by dsimp only [d]; infer_instance
  have : Surjective d := IsFiniteEtale.surjective d
  let iS : W.left ≅ Limits.pullback (show V.left ⟶ M.C from V.hom) j :=
    (FiniteEtale.forget X ⋙ Over.forget X).mapIso i
  let k : W.left ⟶ N.C := iS.hom ≫ pullback.fst (show V.left ⟶ M.C from V.hom) j ≫ t.inv
  have : IsOpenImmersion k := by dsimp only [k]; infer_instance
  have hboundary : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j := by
    intro y
    apply not_congr
    have hi : Set.range (iS.hom ≫ pullback.fst (show V.left ⟶ M.C from V.hom) j) =
        Set.range (pullback.fst (show V.left ⟶ M.C from V.hom) j) :=
      iS.hom.surjective.range_comp _
    have hy : y ∈ Set.range k ↔
        t.hom y ∈ Set.range (pullback.fst (show V.left ⟶ M.C from V.hom) j) := by
      rw [← hi]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨z, ?_⟩
        change _ = (k ≫ t.hom) z
        simp only [k, Category.assoc, t.inv_hom_id, Category.comp_id]
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        apply t.hom.homeomorph.injective
        change (k ≫ t.hom) z = t.hom y
        simpa only [k, Category.assoc, t.inv_hom_id, Category.comp_id] using hz
    rw [hy, Scheme.Pullback.range_fst]
    rfl
  have hsquare : t.inv ≫ d = V.hom ≫ 𝟙 M.C :=
    (t.inv_hom_id_assoc V.hom).trans (Category.comp_id V.hom).symm
  let : Algebra M.C.functionField V.left.functionField := finiteEtaleFunctionFieldAlgebra V
  have hdegreeV : finrankAlong K (M.finiteEtaleFieldMap N d hd) =
      Nat.card ((FiniteEtale.fiber (xi ≫ j)).obj V) := by
    change finrankAlong K (M.finiteCurveFieldMap N d hd d.surjective) = _
    calc
      _ = Module.finrank M.C.functionField V.left.functionField :=
        finrankAlong_openCover_eq_actual M N (𝟙 M.C) V d hd d.surjective t.inv hsquare
      _ = Nat.card (Aut V) :=
        (natCard_finiteEtaleAut_eq_finrank_functionField_of_isGalois V inferInstance).symm
      _ = _ := (isGalois_iff_card_aut_eq_card_fiber
        (FiniteEtale.fiber (xi ≫ j)) V).mp inferInstance
  let eF := (FintypeCat.equivEquivIso.symm ((FiniteEtale.fiber xi).mapIso i)).trans
    (FiniteEtale.pointedPullbackFiberEquiv j xi (xi ≫ j) rfl V)
  have hdegree : finrankAlong K (M.finiteEtaleFieldMap N d hd) =
      Nat.card ((FiniteEtale.fiber xi).obj W) := hdegreeV.trans (Nat.card_congr eF).symm
  have hpos : 0 < finrankAlong K (M.finiteEtaleFieldMap N d hd) := by
    rw [hdegree]
    exact Nat.card_pos
  have htest := M.one_boundary_cover_type_test_of_isUnit
    N d hd j k hboundary hr hpos hg n hn hn₁ xiW
  rwa [hdegree] at htest

/-- The actual specified invertible cyclic cover has the one-boundary exponent in the
cyclic-cover rank formula. Its compactification and absence of ramification are proved
internally. -/
theorem one_boundary_cyclic_cover_type_test_of_isUnit
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    (p : ℕ+) (hp : IsUnit ((p : ℕ) : K))
    (W : FiniteEtale X) [IsGalois W]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ X) (xiW : Spec (.of Ω) ⟶ W.left)
    (w : (FiniteEtale.fiber xi).obj W)
    (eW : (Aut W)ᵐᵒᵖ ≃* Multiplicative (Additive (rootsOfUnity (p : ℕ) K)))
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K)) (hn₁ : 1 < (n : ℕ)) :
    Nat.log (n : ℕ) (Nat.card (Sheaf.H.{0}
      ((constantSheaf W.left.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))) 1)) =
      1 + (p : ℕ) * (2 * genusFF K F - 1) := by
  obtain ⟨V, hV, _, i, _⟩ := exists_compactificationCover_of_boundaryCard_le_one
    M ε j hj (by omega) p hp xi W inferInstance w eW
  let : IsGalois V := hV
  have htest := one_boundary_pullback_cover_type_test_of_isUnit
    M hg j hr W V i xi xiW n hn hn₁
  have : NeZero (p : ℕ) := ⟨p.ne_zero⟩
  have : NeZero ((p : ℕ) : K) := ⟨hp.ne_zero⟩
  have hdegree : Nat.card ((FiniteEtale.fiber xi).obj W) = (p : ℕ) := by
    calc
      _ = Nat.card (Aut W) :=
        ((isGalois_iff_card_aut_eq_card_fiber (FiniteEtale.fiber xi) W).mp
          inferInstance).symm
      _ = Nat.card (Aut W)ᵐᵒᵖ := Nat.card_congr (MulOpposite.opEquiv)
      _ = Nat.card (Multiplicative (Additive (rootsOfUnity (p : ℕ) K))) :=
        Nat.card_congr eW.toEquiv
      _ = (p : ℕ) := HasEnoughRootsOfUnity.natCard_rootsOfUnity K (p : ℕ)
  rwa [hdegree] at htest

end AnabelianGeometry.WeightFiltration
