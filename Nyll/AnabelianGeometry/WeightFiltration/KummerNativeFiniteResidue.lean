/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerNativeFiberRootCoordinate
public import Nyll.JacobianVarieties.Kummer.KummerNativeGenericDisplacement
public import Nyll.AnabelianGeometry.WeightFiltration.NamedKummerFiniteResidue
public import Nyll.EtaleFundamentalGroups.Cohomology.GenericPointCharacterDetection
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison

/-! # The finite residue of the class of an actual cartesian Kummer chart -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Kummer EtaleFundamentalGroups.Cohomology
open scoped FintypeCatDiscrete

namespace AnabelianGeometry.WeightFiltration

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
variable (M : CurveModel K F) (n : ℕ+)
variable {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [CompactSpace X]
variable (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
variable (hn : IsUnit ((n : ℕ) : K))
variable (w : Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n)
variable {Ω : Type} [Field Ω] [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]

/-- An actual cover character is the named Kummer character when the same native root
and deck scalings describe its cartesian generic chart. Its finite residue is therefore
the valuation of the chart radicand modulo the exponent. -/
theorem finiteResidue_of_cartesianRootDisplacement
    (W : FiniteEtale X) (sc : rootsOfUnity (n : ℕ) K → (W ⟶ W)) :
    let a := j.functionFieldMap hj (M.ffEquiv (w.val : F))
    let f := X.fromSpecStalk (genericPoint X)
    let e := baseToFunctionField (j ≫ M.toBase)
    ∀ (β : Ω), β ^ (n : ℕ) = algebraMap X.functionField Ω a →
    ∀ (b : Spec (.of (AffineKummerRootAlgebra (n : ℕ) a)) ⟶ W.left),
    IsPullback (kummerAffineRootProjection (n : ℕ) a) b f W.hom →
    (∀ ζ, kummerAffineScaleMap (n : ℕ) a (restrictRootsOfUnity e (n : ℕ) ζ) ≫ b =
      b ≫ (sc ζ).left) →
    let : IsSepClosed Ω := IsSepClosure.sep_closed X.functionField
    let η := Spec.algebraMap X.functionField Ω
    let basePoint := η ≫ f
    let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let : NeZero ((n : ℕ) : K) := ⟨hn.ne_zero⟩
    ∀ c : FiniteKummerH1 K X n,
      (∀ (g : Aut (FiniteEtale.fiber basePoint)) (t : (FiniteEtale.fiber basePoint).obj W),
        g.asIso.hom.app W t =
          (FiniteEtale.fiber basePoint).map
            (sc ((finiteH1CharacterEquiv A basePoint c).toMul g)) t) →
      ∀ p : M.openBoundaryPlaces j,
        finiteResidue M n j hj hn basePoint c p = (p.val.ord (w.val : F) : ZMod (n : ℕ)) := by
  intro a f e β hβ b hP hScale isClosed η basePoint A hnN hnK c hc p
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  let χ := CurveModel.OpenKummer.kummerMonodromyCharacter M (M.openBoundaryPlaces j) n w j hj
    (M.place_not_mem_openBoundaryPlaces j) hn basePoint
  obtain ⟨t, ht⟩ := CurveModel.OpenKummer.exists_nativeRootPoint_with_namedKummerDisplacement
    M n j hj hn w W sc β hβ b hP.w.symm hScale
  have ha : a ≠ 0 := by
    intro h
    apply (Units.ne_zero w.val)
    apply M.ffEquiv.injective
    apply (j.functionFieldMap hj).injective
    exact h.trans (by rw [map_zero, map_zero])
  have hχ : (finiteH1CharacterEquiv A basePoint c).toMul = χ := by
    apply ContinuousMonoidHom.ext
    intro g
    obtain ⟨σ, rfl⟩ := FiniteEtale.genericFieldAction_surjective X Ω g
    let γ := FiniteEtale.fundamentalGroupHom f η
      (toAut (FiniteEtale.fiber η) (Ω ≃ₐ[X.functionField] Ω) σ)
    obtain ⟨ζ, _, hunique⟩ := existsUnique_cartesianRootFiberScale (Ω := Ω) a e n hn ha
      W sc f b hP hScale t (γ.asIso.hom.app W t)
    exact (hunique _ (hc γ t).symm).trans (hunique _ (ht σ).symm).symm
  let E := finiteH1CharacterEquiv A basePoint
  have he : c = CurveModel.OpenKummer.kummerEtaleClass M (M.openBoundaryPlaces j) n w j hj
      (M.place_not_mem_openBoundaryPlaces j) hn basePoint := by
    change c = E.symm (Additive.ofMul χ)
    have hE : E c = Additive.ofMul χ := hχ
    exact (E.symm_apply_apply c).symm.trans (congrArg E.symm hE)
  rw [he]
  exact finiteResidue_namedKummer_apply M n j hj hn basePoint w p

end AnabelianGeometry.WeightFiltration
