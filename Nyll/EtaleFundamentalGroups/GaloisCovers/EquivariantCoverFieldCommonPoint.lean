/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.EquivariantFiberCoverIso
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteDivisorialFiniteQuotientCompatibility
public import Nyll.SchemeTheory.Morphisms.DominantBaseChange
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

/-! # The same pointed generic lift along an actual cover base change -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups

universe u

/-- Changing the displayed equality for the arithmetic basepoint preserves
the action on that same finite fiber. -/
theorem pointedFiberEquiv_smul_of_point_eq
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (b : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (hb : y ≫ b = x) (W : FiniteEtale X)
    (g : π₁ᵉᵗ(y)) (z : (fiber (y ≫ b)).obj W) :
    let E := FintypeCat.equivEquivIso.symm ((eqToIso (congrArg fiber hb)).app W)
    E (fundamentalGroupHom b y g • z) = pointedFundamentalGroupHom b y x hb g • E z := by
  subst x
  rfl

/-- The pullback fiber comparison is the first projection of the same
geometric lift, with its original target point explicitly transported. -/
theorem pointedPullbackFiberEquiv_fiberObjEquivHom_left
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (b : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (hb : y ≫ b = x) (W : FiniteEtale X)
    (z : (fiber y).obj ((FiniteEtale.pullback b).obj W)) :
    (fiberObjEquivHom x W (pointedPullbackFiberEquiv b y x hb W z)).left =
      (fiberObjEquivHom y ((FiniteEtale.pullback b).obj W) z).left ≫
        Limits.pullback.fst W.hom b := by
  subst x
  exact pullbackFiberIso_hom_fiberObjEquivHom_left b y W z

/-- The original pointed base-change chart and its function-field comparison
on every lift of the same finite fiber. -/
def EquivariantPointedCoverFieldSquare
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsNormalIntegral X] [IsNormalIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (b : Y ⟶ X)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    (hb : Y.genericExtensionMorphism Ω ≫ b = X.genericExtensionMorphism Ω)
    (A : FiniteEtale X) (G : FiniteEtale Y) [IsConnected A] [IsConnected G]
    (E : (fiber (Y.genericExtensionMorphism Ω)).obj G ≃
      (fiber (X.genericExtensionMorphism Ω)).obj A) : Prop :=
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    ∃ J : G ≅ (FiniteEtale.pullback b).obj A,
      let f : G.left ⟶ A.left := J.hom.left ≫ Limits.pullback.fst A.hom b
      ∃ hf : DenseRange f,
        (∀ z, pointedPullbackFiberEquiv b (Y.genericExtensionMorphism Ω)
          (X.genericExtensionMorphism Ω) hb A
            ((fiber (Y.genericExtensionMorphism Ω)).map J.hom z) = E z) ∧
        ∀ z, (finiteEtaleFiberPointFunctionFieldAlgHom G z).toRingHom.comp
          (f.denseFieldMap hf) =
            (finiteEtaleFiberPointFunctionFieldAlgHom A (E z)).toRingHom

/-- An equivariant comparison of the original geometric and arithmetic fibers
produces a literal base-change isomorphism. On the selected function-field
embeddings the geometric and arithmetic lifts use the same coefficient map. -/
theorem exists_equivariantPointedCover_fieldSquare
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsNormalIntegral X] [IsNormalIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [ConnectedSpace Y]
    (b : Y ⟶ X) [IsDominant b]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    (hb : Y.genericExtensionMorphism Ω ≫ b = X.genericExtensionMorphism Ω)
    (A : FiniteEtale X) (G : FiniteEtale Y) [IsConnected A] [IsConnected G]
    (E : (fiber (Y.genericExtensionMorphism Ω)).obj G ≃
      (fiber (X.genericExtensionMorphism Ω)).obj A)
    (hE : ∀ γ z, E (γ • z) = pointedFundamentalGroupHom b
      (Y.genericExtensionMorphism Ω) (X.genericExtensionMorphism Ω) hb γ • E z) :
    EquivariantPointedCoverFieldSquare b Ω hb A G E := by
  unfold EquivariantPointedCoverFieldSquare
  intro intA intG algA algG
  let y := Y.genericExtensionMorphism Ω
  let x := X.genericExtensionMorphism Ω
  let P := pointedPullbackFiberEquiv b y x hb A
  let T := E.trans P.symm
  have hT (γ : π₁ᵉᵗ(y)) (z : (fiber y).obj G) : T (γ • z) = γ • T z := by
    apply P.injective
    change P (P.symm (E (γ • z))) = P (γ • P.symm (E z))
    rw [P.apply_symm_apply, pointedPullbackFiberEquiv_smul b y x hb A,
      P.apply_symm_apply, hE]
  let J := coverIsoOfEquivariantFiberEquiv (fiber y) T hT
  let π : ((FiniteEtale.pullback b).obj A).left ⟶ A.left := Limits.pullback.fst A.hom b
  let f : G.left ⟶ A.left := J.hom.left ≫ π
  let : IsDominant π := isDominant_pullback_fst_of_isOpenMap A.hom b A.hom.isOpenMap
  let : IsIso J.hom.left := by
    change IsIso ((FiniteEtale.forget Y ⋙ CategoryTheory.Over.forget Y).map J.hom)
    infer_instance
  have hf : DenseRange f := π.denseRange.comp J.hom.left.surjective.denseRange π.continuous
  have hJ (z : (fiber y).obj G) : P ((fiber y).map J.hom z) = E z := by
    have hz := coverIsoOfEquivariantFiberEquiv_hom_apply (fiber y) T hT z
    exact (congrArg P hz).trans (P.apply_symm_apply (E z))
  refine ⟨J, hf, hJ, fun z => ?_⟩
  let iG := (finiteEtaleFiberPointFunctionFieldAlgHom G z).toRingHom
  let iA := (finiteEtaleFiberPointFunctionFieldAlgHom A (E z)).toRingHom
  let gG := (fiberObjEquivHom y G z).left
  let gA := (fiberObjEquivHom x A (E z)).left
  have hpt : gG ≫ f = gA := by
    have hh := pointedPullbackFiberEquiv_fiberObjEquivHom_left b y x hb A
      ((fiber y).map J.hom z)
    have hnat := fiberObjEquivHom_naturality y J.hom z
    have hnat' := congrArg
      (fun g : Over.mk y ⟶ ((FiniteEtale.pullback b).obj A).toComma => g.left) hnat
    change gG ≫ J.hom.left = (fiberObjEquivHom y ((FiniteEtale.pullback b).obj A)
      ((fiber y).map J.hom z)).left at hnat'
    exact (Category.assoc gG J.hom.left π).symm.trans
      ((congrArg (fun g => g ≫ π) hnat').trans
        (hh.symm.trans (congrArg (fun w => (fiberObjEquivHom x A w).left) (hJ z))))
  have hG : Spec.map (CommRingCat.ofHom iG) ≫ G.left.fromSpecStalk (genericPoint G.left) = gG :=
    (finiteEtaleGenericHomFunctionFieldAlgHom_spec G (fiberObjEquivHom y G z)).trans
      (Category.id_comp gG)
  have hA : Spec.map (CommRingCat.ofHom iA) ≫ A.left.fromSpecStalk (genericPoint A.left) = gA :=
    (finiteEtaleGenericHomFunctionFieldAlgHom_spec A (fiberObjEquivHom x A (E z))).trans
      (Category.id_comp gA)
  have hs : CommRingCat.ofHom (iG.comp (f.denseFieldMap hf)) = CommRingCat.ofHom iA := by
    apply Spec.map_injective
    apply (cancel_mono (A.left.fromSpecStalk (genericPoint A.left))).mp
    change Spec.map (CommRingCat.ofHom (f.denseFieldMap hf) ≫ CommRingCat.ofHom iG) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Spec_functionFieldMap_fromSpecStalk f hf,
      ← Category.assoc, hG, hA]
    exact hpt
  exact congrArg CommRingCat.Hom.hom hs

/-- Derive the common cover field square from an existential equivariant
fiber comparison, retaining the same fiber equivalence. -/
theorem exists_equivariantPointedCover_fieldSquare_of_exists
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsNormalIntegral X] [IsNormalIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [ConnectedSpace Y] (b : Y ⟶ X) [IsDominant b]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    (hb : Y.genericExtensionMorphism Ω ≫ b = X.genericExtensionMorphism Ω)
    (A : FiniteEtale X) (G : FiniteEtale Y) [IsConnected A] [IsConnected G]
    (h : ∃ E : (fiber (Y.genericExtensionMorphism Ω)).obj G ≃
        (fiber (X.genericExtensionMorphism Ω)).obj A,
      ∀ γ z, E (γ • z) = pointedFundamentalGroupHom b
        (Y.genericExtensionMorphism Ω) (X.genericExtensionMorphism Ω) hb γ • E z) :
    ∃ E : (fiber (Y.genericExtensionMorphism Ω)).obj G ≃
        (fiber (X.genericExtensionMorphism Ω)).obj A,
      EquivariantPointedCoverFieldSquare b Ω hb A G E := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, exists_equivariantPointedCover_fieldSquare b Ω hb A G E hE⟩

end EtaleFundamentalGroups
