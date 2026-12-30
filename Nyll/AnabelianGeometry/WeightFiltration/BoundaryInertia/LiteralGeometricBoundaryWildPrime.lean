/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspWildChartImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildSubgroup
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspAmbientContraction
public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage

/-! # A contracted wild prime on the literal compactification -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia
open NeronModelInfra AnabelianGeometry.CuspidalInertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k κ : Type) [Field k] [Field κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
  {C U : Scheme} [IsIntegral C] [IsIntegral U] (c : C ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : U ⟶ C) [IsOpenImmersion i]

local notation "Z" => pullback c (specMap k κ)
local notation "Y" => pullback (specMap k κ) (i ≫ c)
local notation "d" => pullback.snd c (specMap k κ)
local notation "a" => pullback.fst c (specMap k κ)
local notation "u" => pullback.snd (specMap k κ) (i ≫ c)

variable [IsIntegral (pullback c (specMap k κ))] [IsIntegral (pullback (specMap k κ) (i ≫ c))]
  (j : pullback (specMap k κ) (i ≫ c) ⟶ pullback c (specMap k κ)) [IsOpenImmersion j]
  [IsProper (pullback.snd c (specMap k κ))]
  [SmoothOfRelativeDimension 1 (pullback.snd c (specMap k κ))]

local notation "L" => Scheme.functionField (pullback c (specMap k κ))
local notation "F" => C.functionField

variable (Ω : Type) [Field Ω] [IsSepClosed Ω]
  [Algebra (Scheme.functionField (pullback c (specMap k κ))) Ω]
  [IsSepClosure (Scheme.functionField (pullback c (specMap k κ))) Ω]
  [Algebra C.functionField Ω] [IsSepClosure C.functionField Ω] [Algebra κ Ω] [Algebra k Ω]
  [Algebra C.functionField (Scheme.functionField (pullback c (specMap k κ)))]
  [Algebra k C.functionField]
  [IsScalarTower C.functionField (Scheme.functionField (pullback c (specMap k κ))) Ω]
  [IsScalarTower k κ Ω] [IsScalarTower k C.functionField Ω]
  [Algebra (Scheme.functionField (pullback c (specMap k κ)))
    (Scheme.functionField (pullback (specMap k κ) (i ≫ c)))]
  [Algebra (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) Ω]
  [IsSepClosure (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) Ω]
  [IsScalarTower (Scheme.functionField (pullback c (specMap k κ)))
    (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) Ω]

local notation "M" => CurveModel.ofSmoothProperCurve (k := κ) (C := Z) d

/-- Transport a single normalized prime while retaining the exact geometric
and arithmetic generic points of the original curve. -/
theorem native_geometricWild_at_contractedPrime
    (r : ℕ) [Fact r.Prime] [CharP k r]
    (pg : Spec L ⟶ Y) (pa : Spec F ⟶ U)
    (hj : DenseRange (⇑j : (Y : Scheme) → (Z : Scheme)))
    (hfield : algebraMap L (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) =
      j.denseFieldMap hj)
    (hchart : (Y : Scheme).genericExtensionMorphism Ω ≫ 𝟙 Y = ξ L Ω ≫ pg)
    (hpoint : (ξ L Ω ≫ pg) ≫ u = ξ F Ω ≫ pa)
    (hk : algebraMap k F = baseToFunctionField c)
    (hκ : ∀ t : κ, algebraMap L Ω (baseToFunctionField d t) = algebraMap κ Ω t) :
    let _ : Algebra κ L := (baseToFunctionField d).toAlgebra
    let T := (M)
    ∀ (_hF : algebraMap F L = T.constantBaseEmbedding c (Iso.refl Z))
      (s : SchemeHomOver (𝟙 (Spec (.of κ))) T.toBase)
      (_hs : T.pointEquivPlace s ∈ T.openBoundaryPlaces j),
    let v := T.pointEquivPlace s
    let R := v.toValuationSubring
    let _ : Algebra R Ω := Algebra.ofSubsemiring R
    let _ : IsScalarTower R L Ω := IsScalarTower.of_algebraMap_eq' rfl
    let y := a (s.val (IsLocalRing.closedPoint κ))
    ∀ (hy : IsClosed ({y} : Set C)),
    let A₀ := C.presheaf.stalk y
    let _ : IsDiscreteValuationRing A₀ :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c y hy
    let _ : Algebra A₀ Ω := ((algebraMap F Ω).comp (algebraMap A₀ F)).toAlgebra
    let _ : IsScalarTower A₀ F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q : Ideal (normalizationCommAlgCat R Ω)) (_ : Q.IsMaximal),
    ∃ (Qa : Ideal (normalizationCommAlgCat A₀ Ω)) (_ : Qa.IsMaximal),
      NormalizationPrimeContractsAlongAmbient Qa Q ∧
      ((actualNormalizationWildSubgroup R L Ω Q).map
        ((fieldSourceAbsoluteGaloisHom L Ω pg).toMonoidHom.comp
          (actualNormalizationInertiaInclusion R L Ω Q).hom')).map
        (pointedFundamentalGroupHom u (ξ L Ω ≫ pg) (ξ F Ω ≫ pa) hpoint).toMonoidHom =
        (actualNormalizationWildSubgroup A₀ F Ω Qa).map
          ((fieldSourceAbsoluteGaloisHom F Ω pa).toMonoidHom.comp
            (actualNormalizationInertiaInclusion A₀ F Ω Qa).hom') := by
  intro alg T hF s hs v R aR tR y hy A₀ hD aA tA Q hQ
  let : IsScalarTower κ L Ω := IsScalarTower.of_algebraMap_eq (fun t => (hκ t).symm)
  let (p : T.openBoundaryPlaces j) : Algebra p.val.toValuationSubring Ω :=
    Algebra.ofSubsemiring p.val.toValuationSubring
  let (p : T.openBoundaryPlaces j) : IsScalarTower p.val.toValuationSubring L Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsOpenImmersion (show Y ⟶ T.C from j) := inferInstanceAs (IsOpenImmersion j)
  have hfield' : algebraMap L (Scheme.functionField (pullback (specMap k κ) (i ≫ c))) =
      (j.denseFieldMap hj).comp T.ffEquiv.toRingHom := by
    rw [hfield]
    ext z
    rfl
  have ha := exists_native_closedCusp_wild_image_in_charts
    k κ c i T (Iso.refl Z) (Category.id_comp d) j hj hfield' hk hF
    r s hs pg pa Q hQ hchart hpoint
  let y' : C := ((𝟙 (Z : Scheme)) ≫ a) (s.val (IsLocalRing.closedPoint κ))
  have he : y' = y :=
    congrArg (fun f : Z ⟶ C => f (s.val (IsLocalRing.closedPoint κ))) (Category.id_comp a)
  let P (z : C) (hz : IsClosed ({z} : Set C)) : Prop := by
    let B := C.presheaf.stalk z
    let _ : IsDiscreteValuationRing B :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c z hz
    let _ : Algebra B Ω := ((algebraMap F Ω).comp (algebraMap B F)).toAlgebra
    let _ : IsScalarTower B F Ω := IsScalarTower.of_algebraMap_eq' rfl
    exact ∃ (Qa : Ideal (normalizationCommAlgCat B Ω)) (_ : Qa.IsMaximal),
      NormalizationPrimeContractsAlongAmbient Qa Q ∧
      ((actualNormalizationWildSubgroup R L Ω Q).map
        ((fieldSourceAbsoluteGaloisHom L Ω pg).toMonoidHom.comp
          (actualNormalizationInertiaInclusion R L Ω Q).hom')).map
        (pointedFundamentalGroupHom u (ξ L Ω ≫ pg) (ξ F Ω ≫ pa) hpoint).toMonoidHom =
        (actualNormalizationWildSubgroup B F Ω Qa).map
          ((fieldSourceAbsoluteGaloisHom F Ω pa).toMonoidHom.comp
            (actualNormalizationInertiaInclusion B F Ω Qa).hom')
  have hy' : IsClosed ({y'} : Set C) :=
    T.constantPullbackProjection_isClosedPoint c (Iso.refl Z)
      (pointEquivClosedPoint T.toBase s)
  have hP : P y' hy' := ha
  have hEq (z z' : C) (hz : IsClosed ({z} : Set C)) (hz' : IsClosed ({z'} : Set C))
      (h : z = z') : P z hz = P z' hz' := by
    subst z'
    rfl
  exact Eq.mp (hEq y' y hy' hy he) hP

end AnabelianGeometry.WeightFiltration
