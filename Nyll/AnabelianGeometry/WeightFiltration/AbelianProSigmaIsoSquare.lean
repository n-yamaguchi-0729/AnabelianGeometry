/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyPullbackIso

public import Nyll.AnabelianGeometry.WeightFiltration.PointedCoverArithmeticGeometricSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.ProCGroups.Abelian.SigmaCoverImage

/-! # The abelian pro-Sigma comparison in an isomorphic pointed square -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

private theorem abelianProSigmaMap_pointed_bijective
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (h : x ≫ f = y) (sigma : Set ℕ)
    (hf : Function.Bijective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom f x))) :
    Function.Bijective
      (AbelianProSigmaQuotient.map sigma (pointedFundamentalGroupHom f x y h)) := by
  subst y
  exact hf

private theorem abelianProSigmaMap_morphism_iso_bijective
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (e : X ≅ Y) (x : Spec (.of Ω) ⟶ X) (sigma : Set ℕ) :
    Function.Bijective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom e.hom x)) := by
  let : (FiniteEtale.pullback e.hom).IsEquivalence :=
    (MorphismProperty.Over.pullbackIso (@IsFiniteEtale) ⊤ e.symm).isEquivalence_functor
  let d := fundamentalGroupEquivOfPullbackEquivalence e.hom x
  exact (AbelianProSigmaQuotient.congr sigma d).bijective

/-- An actual commuting square of scheme isomorphisms transports the
abelian pro-Sigma comparison between the two original pointed maps. -/
theorem abelianProSigmaMap_bijective_of_iso_square
    {X Y X' Y' : Scheme.{u}}
    [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace X'] [ConnectedSpace Y']
    (f : X ⟶ Y) (g : X' ⟶ Y') (eX : X ≅ X') (eY : Y ≅ Y')
    (h : f ≫ eY.hom = eX.hom ≫ g)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) (sigma : Set ℕ)
    (hg : Function.Bijective
      (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom g (x ≫ eX.hom)))) :
    Function.Bijective
      (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom f x)) := by
  let y := x ≫ f
  let x' := x ≫ eX.hom
  let y' := y ≫ eY.hom
  have hy' : x' ≫ g = y' :=
    (Category.assoc x eX.hom g).trans
      ((congrArg (fun t => x ≫ t) h.symm).trans (Category.assoc x f eY.hom).symm)
  let U := fundamentalGroupHom f x
  let V := fundamentalGroupHom eY.hom y
  let W := fundamentalGroupHom eX.hom x
  let T := pointedFundamentalGroupHom g x' y' hy'
  have hs : V.comp U = T.comp W :=
    pointedFundamentalGroupHom_commSquare f eY.hom eX.hom g h x y x' y'
      rfl rfl rfl hy'
  let abU := AbelianProSigmaQuotient.map sigma U
  let abV := AbelianProSigmaQuotient.map sigma V
  let abT := AbelianProSigmaQuotient.map sigma T
  let abW := AbelianProSigmaQuotient.map sigma W
  have hab : abV.comp abU = abT.comp abW := by
    apply AbelianProSigmaQuotient.hom_ext
    intro z
    exact congrArg (AbelianProSigmaQuotient.mk sigma _) (DFunLike.congr_fun hs z)
  have hT : Function.Bijective abT := abelianProSigmaMap_pointed_bijective g x' y' hy' sigma hg
  have hW : Function.Bijective abW := abelianProSigmaMap_morphism_iso_bijective eX x sigma
  have hV : Function.Bijective abV := abelianProSigmaMap_morphism_iso_bijective eY y sigma
  have hB : Function.Bijective (abT.comp abW) := hT.comp hW
  have hA : Function.Bijective (abV.comp abU) := hab.symm ▸ hB
  exact (Function.Bijective.of_comp_iff' hV abU).mp hA

end AnabelianGeometry.WeightFiltration
