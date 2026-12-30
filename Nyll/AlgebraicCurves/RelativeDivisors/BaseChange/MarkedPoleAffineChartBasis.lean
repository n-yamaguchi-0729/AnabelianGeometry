/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Differentials.Kaehler.FunctionField
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # The actual affine chart functions of a marked pole basis -/

@[expose] public section

/-! # The actual affine functions of a marked inverse-ideal basis -/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AlgebraicCurves.RelativeDivisors

/-- The actual map from the chart ring to the function field is linear over
the specified base of the curve. -/
theorem affineChart_functionField_scalarTower
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) (U : X.Opens) [Nonempty U] :
    let : Algebra K Γ(X, U) := algebraOfHom c U
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    IsScalarTower K Γ(X, U) X.functionField := by
  intro sectionsAlgebra fieldAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro r
  exact (germToFunctionField_algebraMap c U r).symm

private theorem normalizedCurveIdealBasis_linearIndependent
    {K B : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (D : Modulus K X.functionField) (I : X.IdealSheafData) (_hIeq : I = curveIdeal c D)
      (hI : I.IsInvertible) [Nonempty I.supportComplement],
      let : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
      ∀ b : Module.Basis B K Γ(I.invModule, ⊤),
      let : Algebra K Γ(X, I.supportComplement) := algebraOfHom c I.supportComplement
      LinearIndependent K (fun i => markedPoleSectionFunction I hI (b i)) := by
  intro fieldAlgebra D I hIeq hI complementNonempty sectionsModule b chartAlgebra
  subst I
  let U := (curveIdeal c D).supportComplement
  have : IsScalarTower K Γ(X, U) (↑X.functionField : Type u) :=
    affineChart_functionField_scalarTower c U
  obtain ⟨e, he⟩ := exists_markedPoleSections_equiv_LSpace c D hI
  let l := (Algebra.linearMap Γ(X, U) (↑X.functionField : Type u)).restrictScalars K
  let v := (LSpace D.toDivisor).subtype
  let a := fun i => markedPoleSectionFunction (curveIdeal c D) hI (b i)
  have hExpr : l ∘ a = v ∘ (b.map e) := by
    funext j
    change algebraMap Γ(X, U) (↑X.functionField : Type u) (a j) =
      (e (b j) : (↑X.functionField : Type u))
    exact (he (b j)).symm
  have hL : LinearIndependent K (l ∘ a) := by
    rw [hExpr]
    exact (b.map e).linearIndependent.map' v (Submodule.ker_subtype _)
  exact LinearIndependent.of_comp l hL

/-- The literal section basis restricts to a linearly independent family of
functions on the actual pointed affine chart. Its image in the function
field spans the whole marked Riemann–Roch space. -/
theorem markedPoleSectionBasis_affineChart
    {K B : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of K) ⟶ X) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) (hn : n ≠ 0) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    ∀ (I : X.IdealSheafData) (_hEq : I = σ.ker ^ n)
      (hI : I.IsInvertible) [Nonempty I.supportComplement],
      let : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
      ∀ (b : Module.Basis B K Γ(I.invModule, ⊤)),
      let U := I.supportComplement
      let : Algebra K Γ(X, U) := algebraOfHom c U
      let : IsScalarTower K Γ(X, U) X.functionField :=
    affineChart_functionField_scalarTower c U
      let a := fun i => markedPoleSectionFunction I hI (b i)
      ∃ P : Place K X.functionField,
        σ (IsLocalRing.closedPoint K) = pointOfPlace c P ∧
        (U : Set X) = {pointOfPlace c P}ᶜ ∧
        LinearIndependent K a ∧
        Submodule.map ((Algebra.linearMap Γ(X, U) (↑X.functionField : Type u)).restrictScalars K)
          (Submodule.span K (Set.range a)) = LSpace (Finsupp.single P (n : ℤ)) := by
  intro fieldAlgebra I hEq hI complementNonempty sectionsModule b U chartAlgebra chartTower a
  obtain ⟨P, hP⟩ := exists_markedPolePlace_of_fieldSection c σ hσ
  have hOpen : (U : Set X) = {pointOfPlace c P}ᶜ := by
    change (I.supportComplement : Set X) = _
    rw [hEq]
    exact markedPoleComplement_eq_placeComplement c σ P hP n hn
  have hSpan := markedPoleSectionBasis_span_LSpace c σ P hP n I hEq hI b
  let l := (Algebra.linearMap Γ(X, U) (↑X.functionField : Type u)).restrictScalars K
  have hIeq : I = curveIdeal c (Finsupp.single P n) :=
    hEq.trans (markedPoleIdeal_eq_curveIdeal_single c σ P hP n)
  have hIndependent : LinearIndependent K a :=
    normalizedCurveIdealBasis_linearIndependent c (Finsupp.single P n) I hIeq hI b
  refine ⟨P, hP, hOpen, hIndependent, ?_⟩
  change Submodule.map l (Submodule.span K (Set.range a)) = _
  rw [Submodule.map_span, ← Set.range_comp]
  exact hSpan

/-- A compatible field-fiber section basis gives its complete bounded-pole
family by the actual pullback of the original affine functions. -/
theorem markedPoleSectionBasis_affineChart_of_sectionPullback
    {K B : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral Y]
    (c : Y ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of K) ⟶ Y) (hσ : σ ≫ c = 𝟙 _) (n : ℕ) (hn : n ≠ 0)
    (φ : Y ⟶ X) {I : X.IdealSheafData} {J : Y.IdealSheafData}
    (hJpow : J = σ.ker ^ n) (hI : I.IsInvertible) (hJ : J.IsInvertible)
    [Nonempty J.supportComplement] (hIJ : I.comap φ = J)
    (e : (Scheme.Modules.pullback φ).obj I.invModule ≅ J.invModule)
    (he : Scheme.Modules.pullbackUnitHom φ I.invModuleSection ≫ e.hom = J.invModuleSection)
    (source : B → Γ(I.invModule, ⊤)) :
    let : Module K Γ(J.invModule, ⊤) := moduleSectionsOfHom c J.invModule ⊤
    ∀ (b : Module.Basis B K Γ(J.invModule, ⊤)),
      (∀ i, b i = e.hom.app ⊤ (Scheme.Modules.pullbackLocalSection φ (source i))) →
      let : Algebra K Y.functionField := (baseToFunctionField c).toAlgebra
      let V := J.supportComplement
      let : Algebra K Γ(Y, V) := algebraOfHom c V
      let : IsScalarTower K Γ(Y, V) Y.functionField :=
    affineChart_functionField_scalarTower c V
      let a := fun i => φ.appLE I.supportComplement V (markedPoleComplement_baseChange_le φ hIJ)
        (markedPoleSectionFunction I hI (source i))
      ∃ P : Place K Y.functionField,
        σ (IsLocalRing.closedPoint K) = pointOfPlace c P ∧
        (V : Set Y) = {pointOfPlace c P}ᶜ ∧
        LinearIndependent K a ∧
        Submodule.map ((Algebra.linearMap Γ(Y, V) (↑Y.functionField : Type u)).restrictScalars K)
          (Submodule.span K (Set.range a)) = LSpace (Finsupp.single P (n : ℤ)) := by
  intro sectionModule b hb fieldAlgebra V sectionAlgebra chartTower a
  have hFamily : (fun i => markedPoleSectionFunction J hJ (b i)) = a := by
    funext i
    exact (congrArg (markedPoleSectionFunction J hJ) (hb i)).trans
      (markedPoleSectionFunction_baseChange φ hI hJ hIJ e he (source i))
  exact hFamily ▸ markedPoleSectionBasis_affineChart c σ hσ n hn J hJpow hJ b

end AlgebraicCurves.RelativeDivisors
