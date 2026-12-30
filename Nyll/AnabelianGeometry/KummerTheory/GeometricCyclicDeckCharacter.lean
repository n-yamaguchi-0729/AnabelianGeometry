module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenPlaceTransport
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineRatFuncModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.JacobianVarieties.Kummer.OpenCurveCoverCharacter
public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverFunctionFieldChart
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiberQuotient

/-! # The actual geometric cyclic character on the covering-field coordinate -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open AlgebraicCurve.CurveModel.OpenKummer JacobianVarieties.Kummer
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

private theorem spec_comp_three
    {A B C D : CommRingCat} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    {Y : Scheme} (i : Spec A ⟶ Y) :
    Spec.map h ≫ Spec.map g ≫ Spec.map f ≫ i = Spec.map ((f ≫ g) ≫ h) ≫ i := by
  simp only [Spec.map_comp, Category.assoc]

/-- The generic triangle of the original named cover induces the power map
in the function-field chart of its actual model open. -/
theorem openCyclicCover_power_of_namedChart
    {k : Type} [Field k] {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j] (hj : DenseRange j)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : k))
    (u : Pic0.openKummerUnits k (RatFunc k)
      ((projectiveLineRatFuncModel k).openBoundaryPlaces j) n) :
    let M := projectiveLineRatFuncModel k
    let c := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
    let S := M.openBoundaryPlaces j
    let W := M.openKummerCover S n hn u j hj (M.place_not_mem_openBoundaryPlaces j)
    let f := Polynomial.X ^ (n : ℕ) - Polynomial.C (c (u.val : RatFunc k))
    let g := M.openKummerGenericMap S n u j hj
    ∀ [IsConnected W] (i : W.left ⟶ M.C) [IsOpenImmersion i] (e : AdjoinRoot f ≃+* RatFunc k),
      (∀ z, e (AdjoinRoot.of f z) = ratFuncPowerHom k n n.pos (c.symm z)) →
      (g.toNormalization ≫ i = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        M.C.functionFieldChartPoint M.ffEquiv) →
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      let C := M.ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion
      ∀ z, C.symm (algebraMap U.functionField W.left.functionField (c z)) =
        ratFuncPowerHom k n n.pos z := by
  intro M c S W f g conn i hOpen e he hi integral algebra C
  have hg : g.toNormalization ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap U.functionField (AdjoinRoot f))) ≫
        U.fromSpecStalk (genericPoint U) := by
    change g.toNormalization ≫ g.fromNormalization = g
    exact Scheme.Hom.toNormalization_fromNormalization g
  exact cyclicCover_functionFieldChart_power W n M.ffEquiv i c g.toNormalization e
    (algebraMap U.functionField (AdjoinRoot f)) hg hi he

/-- Actual root scaling on the normalized cover induces the same scaling
of the original root in its function-field chart. -/
theorem openCyclicCover_rootScale_functionField_chart
    {k : Type} [Field k] {U : Scheme}
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C) [IsOpenImmersion j] (hj : DenseRange j)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : k))
    (u : Pic0.openKummerUnits k (RatFunc k) ((projectiveLineRatFuncModel k).openBoundaryPlaces j) n)
    (ζ : rootsOfUnity (n : ℕ) k) :
    let M := projectiveLineRatFuncModel k
    let c := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
    let S := M.openBoundaryPlaces j
    let hi := M.place_not_mem_openBoundaryPlaces j
    let W := M.openKummerCover S n hn u j hj hi
    let f := Polynomial.X ^ (n : ℕ) - Polynomial.C (c (u.val : RatFunc k))
    let g := M.openKummerGenericMap S n u j hj
    ∀ [IsConnected W] (i : W.left ⟶ M.C) [IsOpenImmersion i] (e : AdjoinRoot f ≃+* RatFunc k),
      e (AdjoinRoot.root f) = RatFunc.X →
      (∀ z, e (AdjoinRoot.of f z) = ratFuncPowerHom k n n.pos (c.symm z)) →
      (g.toNormalization ≫ i = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        M.C.functionFieldChartPoint M.ffEquiv) →
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      let C := M.ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion
      let d := kummerCoverRootScale M S n u j hj hi hn ζ
      C.symm (finiteEtaleAutFunctionFieldAlgEquiv W d (C RatFunc.X)) =
        algebraMap k (RatFunc k) (ζ.val : k) * RatFunc.X := by
  intro M c S hi W f g conn i hOpen e hroot hcoeff hchart integral algebra C d
  let p : W.left ⟶ W.left := d.asIso.hom.left
  have hp : DenseRange p := d.asIso.hom.left.surjective.denseRange
  let v := j.denseFieldMap hj (M.ffEquiv (u.val : RatFunc k))
  let ρ := scalarRoot M n j ζ
  let τ := kummerRootScale (n : ℕ) v ρ
  let a := τ.toRingHom.comp (e.symm.toRingHom.comp C.symm.toRingHom)
  have hpoint : g.toNormalization = Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      W.left.functionFieldChartPoint C := by
    apply (cancel_mono i).mp
    have hc := Scheme.functionFieldChartPoint_comp_openImmersion M.ffEquiv i
    exact hchart.trans ((congrArg (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ ·)
      hc).symm.trans (Category.assoc _ _ _).symm)
  have hg : g.toNormalization ≫ p =
      Spec.map (CommRingCat.ofHom a) ≫ W.left.fromSpecStalk (genericPoint W.left) := by
    have hscale : g.toNormalization ≫ p =
        Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ g.toNormalization :=
      toNormalization_kummerNormalizationRootScale M S n u j hj ζ
    refine hscale.trans ((congrArg (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ ·) hpoint).trans ?_)
    exact spec_comp_three (CommRingCat.ofHom C.symm.toRingHom)
      (CommRingCat.ofHom e.symm.toRingHom) (CommRingCat.ofHom τ.toRingHom)
      (W.left.fromSpecStalk (genericPoint W.left))
  have h := DFunLike.congr_fun (presentedOpen_functionFieldChartPoint_coefficients
    p hp M.ffEquiv i g.toNormalization e a hg hchart) (C RatFunc.X)
  have hpre : e.symm RatFunc.X = AdjoinRoot.root f := by
    apply e.injective
    exact (e.apply_symm_apply RatFunc.X).trans hroot.symm
  have hρ : e (algebraMap U.functionField (AdjoinRoot f) (ρ.val : U.functionField)) =
      algebraMap k (RatFunc k) (ζ.val : k) := by
    have hc : c.symm (ρ.val : U.functionField) = algebraMap k (RatFunc k) (ζ.val : k) := by
      apply c.injective
      rw [c.apply_symm_apply]
      exact (M.openFunctionFieldEquiv_algebraMap j (ζ.val : k)).symm
    exact (hcoeff (ρ.val : U.functionField)).trans ((congrArg _ hc).trans
      ((ratFuncPowerHom k n n.pos).commutes (ζ.val : k)))
  have hfield := DFunLike.congr_fun (finiteEtaleAutFunctionFieldAlgEquiv_eq_functionFieldMap W d)
    (C RatFunc.X)
  have hτ : τ (AdjoinRoot.root f) =
      algebraMap U.functionField (AdjoinRoot f) (ρ.val : U.functionField) * AdjoinRoot.root f :=
    kummerRootScale_root (n : ℕ) v ρ
  refine (congrArg C.symm hfield).trans (h.trans ?_)
  change e (τ (e.symm (C.symm (C RatFunc.X)))) = _
  rw [C.symm_apply_apply, hpre, hτ, map_mul, hroot, hρ]

/-- The pointed geometric quotient picks exactly the actual root-scaling
deck automorphism given by the original Kummer character. -/
theorem openKummer_pointedDeck_eq_rootScale
    {k F Ω : Type} [Field k] [IsSepClosed k] [Field F] [Algebra k F] [Field Ω] [IsSepClosed Ω]
    (M : CurveModel k F) (S : Set (Place k F)) (n : ℕ+)
    (u : Pic0.openKummerUnits k F S n) (hn : IsUnit ((n : ℕ) : k))
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hi : ∀ (y : U) (x : closedPoints M.C), x.val = j y → M.placeOfPoint x ∉ S)
    (η : Spec (.of Ω) ⟶ U) :
    let W := M.openKummerCover S n hn u j hj hi
    let : TopologicalSpace (rootsOfUnity (n : ℕ) k) := ⊥
    ∀ (hW : IsGalois W) (w : (fiber η).obj W) (γ : π₁ᵉᵗ(η)),
      (finiteEtaleGaloisCoverQuotientMonoidHom η W hW w γ).unop =
        kummerCoverRootScale M S n u j hj hi hn
          (kummerMonodromyCharacter M S n u j hj hi hn η γ) := by
  intro W top hW w γ
  let : IsGalois W := hW
  let := kummerGeometricRootTorsor M S n u j hj hi hn η
  have := kummerGeometricRootAction_commutes M S n u j hj hi hn η
  let χ := kummerMonodromyCharacter M S n u j hj hi hn η
  apply (evaluationEquivOfIsGalois (fiber η) W w).injective
  rw [evaluationEquivOfIsGalois_apply, evaluationEquivOfIsGalois_apply,
    finiteEtaleGaloisCoverQuotientMonoidHom_evaluation]
  change γ • w = χ γ • w
  change γ • w = kummerMonodromyCharacter M S n u j hj hi hn η γ • w
  rw [kummerMonodromyCharacter_eq_torsorCharacter M S n u j hj hi hn η w]
  exact (sdiv_smul (γ • w) w).symm

end AnabelianGeometry.KummerTheory
