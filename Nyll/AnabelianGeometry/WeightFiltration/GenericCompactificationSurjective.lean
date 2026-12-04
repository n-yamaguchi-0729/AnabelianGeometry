/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiberPathNaturality

public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.AnabelianGeometry.WeightFiltration.PointedCoverArithmeticGeometricSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.StrictHenselianProperFiberSurjective

/-! # The geometric generic open maps onto the proper relative fundamental group -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups CategoryTheory.PreGaloisCategory

namespace AnabelianGeometry.WeightFiltration

universe u

private theorem pointedGroupHom_surjective
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y)
    (hf : Function.Surjective (fundamentalGroupHom f x)) :
    Function.Surjective (pointedFundamentalGroupHom f x y h) := by
  subst y
  exact hf

/-- The original geometric generic open surjects onto the fundamental
group of its proper smooth relative compactification. -/
theorem relativeOpen_generic_compactification_surjective
    (R : Type u) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {C U : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c] [Smooth c] [GeometricallyConnected c]
    [GeometricallyIntegral c]
    (i : U ⟶ C) [IsOpenImmersion i]
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]
    (η : Spec (.of L) ⟶ Spec (.of R))
    (x : Spec (.of Ω) ⟶ pullback η (i ≫ c)) :
    let g := pullback.snd η (i ≫ c)
    Function.Surjective ((fundamentalGroupHom i (x ≫ g)).comp (fundamentalGroupHom g x)) := by
  intro g
  let b := coefficientModelMap η c i
  let : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback η c i).flip inferInstance
  let e := pullbackSymmetry η c
  let j := b ≫ e.hom
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (b ≫ e.hom))
  let π := pullback.snd c η
  let : IsIntegral (pullback c η : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton π
  let : Smooth π := inferInstanceAs (Smooth (pullback.snd c η))
  let : IsNormalIntegral (pullback c η) := Smooth.isNormalIntegral_of_isIntegral π
  let : IsLocallyNoetherian (pullback c η : Scheme) := LocallyOfFiniteType.isLocallyNoetherian π
  let q := pullback.fst c η
  have hJ : g ≫ i = j ≫ q := by
    change g ≫ i = (b ≫ e.hom) ≫ q
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact (pullback.lift_snd _ _ _).symm
  let z := (x ≫ g) ≫ i
  have hz : (x ≫ j) ≫ q = z :=
    (Category.assoc x j q).trans
      ((congrArg (fun f => x ≫ f) hJ.symm).trans (Category.assoc x g i).symm)
  let : Nonempty (pullback η (i ≫ c) : Scheme) := Nonempty.map x inferInstance
  let f := pointedFundamentalGroupHom q (x ≫ j) z hz
  have hF : Function.Surjective f :=
    pointedGroupHom_surjective q (x ≫ j) z hz
      (fundamentalGroupHom_smoothProper_fiberFst_surjective_of_strictHenselian R c η (x ≫ j))
  have hG : Function.Surjective (fundamentalGroupHom j x) :=
    fundamentalGroupHom_surjective_of_isOpenImmersion j x
  have hcomp : (fundamentalGroupHom i (x ≫ g)).comp (fundamentalGroupHom g x) =
      f.comp (fundamentalGroupHom j x) :=
    pointedFundamentalGroupHom_commSquare g i j q hJ x (x ≫ g) (x ≫ j) z
      rfl rfl rfl hz
  rw [hcomp]
  exact hF.comp hG

/-- The generic surjection to the proper relative group is compatible with
the path on the relative open used to compare with the closed fibre. -/
theorem relativeOpen_generic_compactification_surjective_along_path
    (R : Type u) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    {C U : Scheme.{u}} (c : C ⟶ Spec (.of R)) [IsProper c] [Smooth c] [GeometricallyConnected c]
    [GeometricallyIntegral c] (i : U ⟶ C) [IsOpenImmersion i]
    {L Ω Λ : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω] [Field Λ]
    (η : Spec (.of L) ⟶ Spec (.of R))
    (x : Spec (.of Ω) ⟶ pullback η (i ≫ c)) (y : Spec (.of Λ) ⟶ U)
    (t : fiber (x ≫ pullback.snd η (i ≫ c)) ≅ fiber y) :
    let g := pullback.snd η (i ≫ c)
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom g x)
    Function.Surjective ((fundamentalGroupHom i y).comp α) := by
  intro g α
  have hs := relativeOpen_generic_compactification_surjective R c i η x
  let v := continuousConjAut (fiberIsoPushAlong i (x ≫ g) y t)
  intro z
  obtain ⟨w, hw⟩ := v.surjective z
  obtain ⟨a, ha⟩ := hs w
  refine ⟨a, ?_⟩
  have he := fundamentalGroupHom_conjAut i (x ≫ g) y t (fundamentalGroupHom g x a)
  exact he.symm.trans ((congrArg v ha).trans hw)

end AnabelianGeometry.WeightFiltration
