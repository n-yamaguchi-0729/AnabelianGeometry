module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.JacobianVarieties.Kummer.OpenCurveCoverGenericCharacter
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.EtaleFundamentalGroups.Inertia.GenericLiftPointComparison
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity
public import Nyll.AnabelianGeometry.KummerTheory.GeometricCyclicDeckCharacter

/-! # The native deck character on any actual cyclic power chart -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicCurve.CurveModel.OpenKummer EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

/-- On the actual geometric generic point, the absolute-field action on a
chosen Kummer root has the original named character. -/
theorem openKummer_absoluteGeneric_character_mul_root
    {k F Ω : Type} [Field k] [IsSepClosed k] [Field F] [Algebra k F] [Field Ω]
    (M : CurveModel k F) (S : Set (Place k F)) (n : ℕ+)
    (w : Pic0.openKummerUnits k F S n)
    {U : Scheme} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hi : ∀ (y : U) (x : closedPoints M.C), x.val = j y → M.placeOfPoint x ∉ S)
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (β : Ω) (hβ : β ^ (n : ℕ) = algebraMap U.functionField Ω
      (j.denseFieldMap hj (M.ffEquiv (w.val : F))))
    (hn : IsUnit ((n : ℕ) : k)) (σ : Gal(Ω/U.functionField)) :
    let : TopologicalSpace (rootsOfUnity (n : ℕ) k) := ⊥
    let η := U.genericExtensionMorphism Ω
    let χ := kummerMonodromyCharacter M S n w j hj hi hn η
    algebraMap U.functionField Ω (baseToFunctionField (j ≫ M.toBase)
      ((χ (absoluteGenericGaloisToFundamentalGroup U Ω σ)).val : k)) * β = σ β := by
  intro top η χ
  let g := U.fromSpecStalk (genericPoint U)
  have h := DFunLike.congr_fun
    (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω) σ
  change absoluteGenericGaloisToFundamentalGroup U Ω σ =
    fieldSourceAbsoluteGaloisHom U.functionField Ω g σ at h
  rw [h, fieldSourceAbsoluteGaloisHom_apply_toAut]
  exact kummerMonodromyCharacter_generic_mul_root M S n w j hj hi β hβ hn σ

/-- The original covering-field embedding of a fixed fiber point
intertwines the native deck quotient with absolute generic Galois. -/
theorem pointedFunctionFieldDeck_absolute_apply
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
    (W : FiniteEtale U) (hW : IsGalois W)
    (x : (fiber (U.genericExtensionMorphism Ω)).obj W) (σ : Gal(Ω/U.functionField)) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ b : W.left.functionField,
      finiteEtaleFiberPointFunctionFieldAlgHom W x
        (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
          (U.genericExtensionMorphism Ω) W hW x (absoluteGenericGaloisToFundamentalGroup U Ω σ) b) =
        σ (finiteEtaleFiberPointFunctionFieldAlgHom W x b) := by
  intro galois integral algebra b
  let F := U.functionField
  let G := W.left.functionField
  let η := U.genericExtensionMorphism Ω
  let J := finiteEtaleFiberPointFunctionFieldAlgHom W x
  let γ := absoluteGenericGaloisToFundamentalGroup U Ω σ
  let q := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom η W hW x
  let hη := fieldGeometricPoint_comp_genericExtensionMorphism U Ω
  let x₀ := (absoluteGenericFiberIso U Ω).inv.app W x
  let g := genericPointLiftRebase hη W
    (fiberObjEquivHom (ξ F Ω ≫ U.genericExtensionMorphism F) W x₀)
  let d := (finiteEtaleGaloisCoverQuotientMonoidHom η W hW x γ).unop
  have hg : g = fiberObjEquivHom η W x :=
    genericPointLiftRebase_absoluteGenericFiberIso Ω hη W x
  let j₀ := finiteEtaleGenericHomFunctionFieldAlgHom W g
  let δ := finiteEtaleAutFunctionFieldAlgEquiv W d
  have h : j₀.comp δ.toAlgHom = σ.toAlgHom.comp j₀ :=
    finiteEtaleGenericHomFunctionFieldAlgHom_absoluteGenericGalois_rebased Ω W hW x σ
  have hJ (z : G) : j₀ z = J z :=
    congrArg (fun p => finiteEtaleGenericHomFunctionFieldAlgHom W p z) hg
  have hd : q γ = finiteEtaleAutFunctionFieldAlgEquiv W d :=
    finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom_apply η W hW x γ
  calc
    J (q γ b) = J (δ b) := congrArg (fun u : Gal(G/F) => J (u b)) hd
    _ = j₀ (δ b) := (hJ (δ b)).symm
    _ = σ (j₀ b) := DFunLike.congr_fun h b
    _ = σ (J b) := congrArg σ (hJ b)

/-- A formula on absolute generic lifts computes the scale on the actual
finite deck quotient, with the original geometric fiber fixed. -/
theorem nativeCoverDeck_scales_of_absoluteRoot
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
    (W : FiniteEtale U) (hW : IsGalois W)
    (x : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra U.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let q := finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
      (U.genericExtensionMorphism Ω) W hW x
    let J := finiteEtaleFiberPointFunctionFieldAlgHom W x
    ∀ (b : W.left.functionField)
      (a : π₁ᵉᵗ(U.genericExtensionMorphism Ω) → W.left.functionField),
      (∀ σ : Gal(Ω/U.functionField),
        J (a (absoluteGenericGaloisToFundamentalGroup U Ω σ)) * J b = σ (J b)) →
      ∀ γ, q γ b = a γ * b := by
  intro galois integral algebra q J b a h γ
  obtain ⟨σ, hγ⟩ := absoluteGenericGaloisToFundamentalGroup_surjective U Ω γ
  have hs : q (absoluteGenericGaloisToFundamentalGroup U Ω σ) b =
      a (absoluteGenericGaloisToFundamentalGroup U Ω σ) * b := by
    apply J.injective
    rw [map_mul]
    exact (pointedFunctionFieldDeck_absolute_apply W hW x σ b).trans (h σ).symm
  exact hγ ▸ hs

end AnabelianGeometry.KummerTheory
