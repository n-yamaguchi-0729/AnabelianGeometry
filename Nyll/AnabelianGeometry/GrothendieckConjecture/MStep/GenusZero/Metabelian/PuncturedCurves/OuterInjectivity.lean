/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.GenusZero.Metabelian.PuncturedCurves.RationalModelInjectivity
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.GeometricOuterAbelianAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.GenusZeroFiniteModels
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.FiniteRationalModelBaseChange
public import Nyll.AnabelianGeometry.WeightFiltration.RationalConfigurations.BareRationalConfigurationCuspRecognition
public import Nyll.AnabelianGeometry.WeightFiltration.SameModelIsoInertia
public import Nyll.AlgebraicCurves.Models.Rational.PuncturedProjectiveLineBoundaryPlaces
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # Injectivity of the original genus-zero metabelian outer map -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The geometric primary abelian action distinguishes the original
hyperbolic genus-zero curve isomorphisms.
The rational chart used for rigidity is constructed from the geometric genus
and the actual set of boundary points. The arithmetic points are arbitrary. -/
theorem proPMetabelianAbelianActionOfSchemeIso_injective_of_geometricGenus_zero
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C₁ C₂ : Scheme}
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (U₁ : C₁.Opens) (U₂ : C₂.Opens)
    (hU₁ : (U₁ : Set C₁).Nonempty) (hU₂ : (U₂ : Set C₂).Nonempty)
    (hg₁ : geometricGenus k c₁ = 0) (hg₂ : geometricGenus k c₂ = 0)
    (hr₁ : 3 ≤ Nat.card
      {x : closedPoints (pullback c₁ (specMap k (AlgebraicClosure k)) : Scheme) //
        x.val ∉ pullback.fst c₁ (specMap k (AlgebraicClosure k)) ⁻¹ᵁ U₁})
    (hr₂ : 3 ≤ Nat.card
      {x : closedPoints (pullback c₂ (specMap k (AlgebraicClosure k)) : Scheme) //
        x.val ∉ pullback.fst c₂ (specMap k (AlgebraicClosure k)) ⁻¹ᵁ U₂})
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ (U₁ : Scheme)) (x₂ : Spec (.of Ω₂) ⟶ (U₂ : Scheme))
    (p : ℕ) [Fact p.Prime] :
    let _N₁ : Nonempty (U₁ : Scheme) := ⟨⟨hU₁.choose, hU₁.choose_spec⟩⟩
    let _N₂ : Nonempty (U₂ : Scheme) := ⟨⟨hU₂.choose, hU₂.choose_spec⟩⟩
    let _S₁ : Surjective (U₁.ι ≫ c₁) :=
      ⟨fun y => ⟨⟨hU₁.choose, hU₁.choose_spec⟩, Subsingleton.elim _ y⟩⟩
    let _S₂ : Surjective (U₂.ι ≫ c₂) :=
      ⟨fun y => ⟨⟨hU₂.choose, hU₂.choose_spec⟩, Subsingleton.elim _ y⟩⟩
    let _I₁ : GeometricallyIntegral (U₁.ι ≫ c₁) :=
      GeometricallyIntegral.comp_of_isOpenImmersion U₁.ι c₁
    let _I₂ : GeometricallyIntegral (U₂.ι ≫ c₂) :=
      GeometricallyIntegral.comp_of_isOpenImmersion U₂.ι c₂
    let _G₁ := GeometricallyIrreducible.geometricallyConnected (U₁.ι ≫ c₁)
    let _G₂ := GeometricallyIrreducible.geometricallyConnected (U₂.ι ≫ c₂)
    let _C₁ := GeometricallyConnected.connectedSpace_of_subsingleton (U₁.ι ≫ c₁)
    let _C₂ := GeometricallyConnected.connectedSpace_of_subsingleton (U₂.ι ≫ c₂)
    Function.Injective (fun I : {I : (U₁ : Scheme) ≅ (U₂ : Scheme) //
      I.hom ≫ (U₂.ι ≫ c₂) = U₁.ι ≫ c₁} =>
      (proPMetabelianOuterOfSchemeIso k (U₁.ι ≫ c₁) (U₂.ι ≫ c₂)
        I.val I.property x₁ x₂ p).geometricAbelianAction) := by
  intro N₁ N₂ S₁ S₂ I₁ I₂ G₁ G₂ Cconn₁ Cconn₂
  obtain ⟨E, s, _, hs, _, _, _, _, _, J, _, hJ, _, _, _⟩ :=
    exists_common_rational_models_of_geometricGenus_zero k c₁ c₂ U₁ U₂ hU₁ hU₂ hg₁ hg₂ hr₁ hr₂
  let κ := AlgebraicClosure k
  let f := U₁.ι ≫ c₁
  let g := U₂.ι ≫ c₂
  let U := pullback (specMap k κ) f
  let V := originalFieldGeometricScheme E κ s
  let T : U ≅ V := scalarExtensionModelIso k E κ f
    ((rationalConfigurationOpen s).ι ≫ π E 1) J hJ
  let M := projectiveLineRatFuncModel κ
  let j₀ := rationalConfigurationBaseChangeChart E κ s
  let j : U ⟶ M.C := T.hom ≫ j₀
  have : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  have : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  have : CompactSpace C₁ := QuasiCompact.compactSpace_of_compactSpace c₁
  have : IsNoetherian C₁ := ⟨⟩
  have : NoetherianSpace (U₁ : Scheme) := by
    change NoetherianSpace (U₁ : Set C₁)
    infer_instance
  have : QuasiSeparatedSpace (U₁ : Scheme) := inferInstance
  have : CompactSpace (U₁ : Scheme) := inferInstance
  have : IsIntegral U := IsIntegral.of_isIso T.inv
  have : CompactSpace U := T.inv.homeomorph.compactSpace
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (T.hom ≫ j₀))
  have hj : j ≫ M.toBase = pullback.fst (specMap k κ) f := by
    change (T.hom ≫ j₀) ≫ π κ 1 = _
    rw [Category.assoc, rationalConfigurationBaseChangeChart_comp_π]
    exact scalarExtensionModelIso_hom_comp_base k E κ f _ J hJ
  have hcard : 3 ≤ Nat.card (M.openBoundaryPlaces j) := by
    have hset : M.openBoundaryPlaces j = M.openBoundaryPlaces j₀ :=
      openBoundaryPlaces_comp_iso M T j₀
    rw [hset]
    exact rationalConfigurationBoundaryPlaces_card_ge_three E κ s hs
  exact proPMetabelianAbelianActionOfSchemeIso_injective_of_rational_model
    k f g M j hj hcard x₁ x₂ p

/-- The natural map from hyperbolic genus-zero curve isomorphisms to marked
pro-`p` metabelian outer isomorphisms is injective. -/
theorem proPMetabelianOuterOfSchemeIso_injective_of_geometricGenus_zero
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C₁ C₂ : Scheme}
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (U₁ : C₁.Opens) (U₂ : C₂.Opens)
    (hU₁ : (U₁ : Set C₁).Nonempty) (hU₂ : (U₂ : Set C₂).Nonempty)
    (hg₁ : geometricGenus k c₁ = 0) (hg₂ : geometricGenus k c₂ = 0)
    (hr₁ : 3 ≤ Nat.card
      {x : closedPoints (pullback c₁ (specMap k (AlgebraicClosure k)) : Scheme) //
        x.val ∉ pullback.fst c₁ (specMap k (AlgebraicClosure k)) ⁻¹ᵁ U₁})
    (hr₂ : 3 ≤ Nat.card
      {x : closedPoints (pullback c₂ (specMap k (AlgebraicClosure k)) : Scheme) //
        x.val ∉ pullback.fst c₂ (specMap k (AlgebraicClosure k)) ⁻¹ᵁ U₂})
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ (U₁ : Scheme)) (x₂ : Spec (.of Ω₂) ⟶ (U₂ : Scheme))
    (p : ℕ) [Fact p.Prime] :
    let _N₁ : Nonempty (U₁ : Scheme) := ⟨⟨hU₁.choose, hU₁.choose_spec⟩⟩
    let _N₂ : Nonempty (U₂ : Scheme) := ⟨⟨hU₂.choose, hU₂.choose_spec⟩⟩
    let _S₁ : Surjective (U₁.ι ≫ c₁) :=
      ⟨fun y => ⟨⟨hU₁.choose, hU₁.choose_spec⟩, Subsingleton.elim _ y⟩⟩
    let _S₂ : Surjective (U₂.ι ≫ c₂) :=
      ⟨fun y => ⟨⟨hU₂.choose, hU₂.choose_spec⟩, Subsingleton.elim _ y⟩⟩
    let _I₁ : GeometricallyIntegral (U₁.ι ≫ c₁) :=
      GeometricallyIntegral.comp_of_isOpenImmersion U₁.ι c₁
    let _I₂ : GeometricallyIntegral (U₂.ι ≫ c₂) :=
      GeometricallyIntegral.comp_of_isOpenImmersion U₂.ι c₂
    let _G₁ := GeometricallyIrreducible.geometricallyConnected (U₁.ι ≫ c₁)
    let _G₂ := GeometricallyIrreducible.geometricallyConnected (U₂.ι ≫ c₂)
    let _C₁ := GeometricallyConnected.connectedSpace_of_subsingleton (U₁.ι ≫ c₁)
    let _C₂ := GeometricallyConnected.connectedSpace_of_subsingleton (U₂.ι ≫ c₂)
    Function.Injective (fun I : {I : (U₁ : Scheme) ≅ (U₂ : Scheme) //
      I.hom ≫ (U₂.ι ≫ c₂) = U₁.ι ≫ c₁} =>
      proPMetabelianOuterOfSchemeIso k (U₁.ι ≫ c₁) (U₂.ι ≫ c₂) I.val I.property x₁ x₂ p) := by
  intro N₁ N₂ S₁ S₂ I₁ I₂ G₁ G₂ Cconn₁ Cconn₂ I J h
  exact proPMetabelianAbelianActionOfSchemeIso_injective_of_geometricGenus_zero
    k c₁ c₂ U₁ U₂ hU₁ hU₂ hg₁ hg₂ hr₁ hr₂ x₁ x₂ p
    (congrArg OuterEquiv.geometricAbelianAction h)

end AnabelianGeometry.WeightFiltration
