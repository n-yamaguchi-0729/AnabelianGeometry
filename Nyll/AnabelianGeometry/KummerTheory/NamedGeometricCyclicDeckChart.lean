module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.GeometricCyclicDeckCharacter
public import Nyll.AnabelianGeometry.KummerTheory.NormalizedCyclicCoverConnected

/-! # A single actual geometric root chart for all cyclic fibers -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace AlgebraicCurve
open AlgebraicCurve.CurveModel.OpenKummer EtaleFundamentalGroups
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

/-- The base and cover charts identify the native cover field inclusion with
the power map on the common rational coordinate. -/
def NativeCyclicPowerChart
    {κ F L : Type} [Field κ] [Field F] [Field L] [Algebra κ F] [Algebra κ L] [Algebra F L]
    (n : ℕ+) (c : RatFunc κ ≃ₐ[κ] F) (C : RatFunc κ ≃ₐ[κ] L) : Prop :=
  ∀ z, C.symm (algebraMap F L (c z)) = ratFuncPowerHom κ n n.pos z

/-- The actual pointed deck quotient acts on the root coordinate by the
specified character. -/
def NativeCyclicDeckRootCharacter
    {κ Ω : Type} [Field κ] [Field Ω] [IsSepClosed Ω]
    {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    [Algebra κ Y.functionField]
    (n : ℕ+) (G : FiniteEtale Y) (hG : IsGalois G) (y : Spec (.of Ω) ⟶ Y)
    (v : (fiber y).obj G) (χ : π₁ᵉᵗ(y) → rootsOfUnity (n : ℕ) κ) :
    let : IsGalois G := hG
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ G.left.functionField :=
      ((algebraMap Y.functionField G.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    (RatFunc κ ≃ₐ[κ] G.left.functionField) → Prop := by
  intro galois integral baseAlgebra constantAlgebra C
  exact ∀ γ, C.symm ((finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom y G hG v γ)
    (C RatFunc.X)) = algebraMap κ (RatFunc κ) (χ γ).val * RatFunc.X

/-- A single power chart of the original normalized geometric cover identifies
each root-scaling automorphism on the function field. -/
theorem exists_namedGeometricCyclicPowerChart
    {k : Type} [Field k]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [CompactSpace U]
    (j : U ⟶ (projectiveLineRatFuncModel k).C)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j] (hj : DenseRange j)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : k))
    (u : Pic0.openKummerUnits k (RatFunc k) ((projectiveLineRatFuncModel k).openBoundaryPlaces j) n)
    (hu : (u.val : RatFunc k) = RatFunc.X) :
    let M := projectiveLineRatFuncModel k
    let S := M.openBoundaryPlaces j
    let hi := M.place_not_mem_openBoundaryPlaces j
    let W := M.openKummerCover S n hn u j hj hi
    let c := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
    let : IsConnected W := normalizedCyclicKummerCover_isConnected j hj n S u hi hn hu
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∃ C : RatFunc k ≃+* W.left.functionField,
      (∀ f, C.symm (algebraMap U.functionField W.left.functionField (c f)) =
        ratFuncPowerHom k n n.pos f) ∧
      ∀ ζ : rootsOfUnity (n : ℕ) k,
        C.symm (finiteEtaleAutFunctionFieldAlgEquiv W (kummerCoverRootScale M S n u j hj hi hn ζ)
          (C RatFunc.X)) = algebraMap k (RatFunc k) (ζ.val : k) * RatFunc.X := by
  intro M S hi W c conn integral algebra
  obtain ⟨eRoot, hRoot, hCoeff, p, _, _, _, _, _, _, J, _, hGeneric⟩ :=
    namedRationalCyclicCover_exists_modelOpen j hj n S u hi hn hu
  let i : W.left ⟶ M.C := J.hom ≫ pullback.fst p j
  have hiOpen : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (J.hom ≫ pullback.fst p j))
  let C := M.ffEquiv.trans i.functionFieldRingEquivOfIsOpenImmersion
  have hPower := @openCyclicCover_power_of_namedChart k _ U _ _ _ j _ hj n hn u
    conn i hiOpen eRoot hCoeff hGeneric
  refine ⟨C, hPower, ?_⟩
  intro ζ
  let scale := @openCyclicCover_rootScale_functionField_chart k ‹Field k› U
    ‹IsIntegral U› ‹IsNormalIntegral U› ‹IsLocallyNoetherian U› ‹CompactSpace U›
  let onOpen := @scale j ‹IsOpenImmersion j› hj
  let onCover := @onOpen n hn u ζ
  let onChart := @onCover conn i hiOpen eRoot
  let withRoot := onChart hRoot
  let withCoefficients := withRoot hCoeff
  let rootScale := withCoefficients hGeneric
  dsimp only [C, W, S, hi, M, conn, integral, algebra]
  exact rootScale

end AnabelianGeometry.KummerTheory
