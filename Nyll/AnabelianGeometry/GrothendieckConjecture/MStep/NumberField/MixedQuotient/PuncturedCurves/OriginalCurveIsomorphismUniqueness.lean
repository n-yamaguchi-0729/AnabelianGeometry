/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianActionDescent
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint

/-! # Uniqueness from the full abelian action of the literal geometric curve -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry.Scheme.TwoAffineOpenCover (specMap)

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A coefficient-linear isomorphism of the original open curves is determined
by its action on the entire literal geometric abelianization. -/
theorem originalSchemeIso_eq_of_literalGeometricAbelianAction_eq
    {k K Ω Λ : Type} [Field k] [Field K] [Algebra k K] [CharZero K] [IsAlgClosed K]
    [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    {C X Y : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j] (g : Y ⟶ Spec (.of k)) :
    let f := j ≫ c
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [IsIntegral U] [CompactSpace U] [ConnectedSpace V]
      [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω],
    let x := U.genericExtensionMorphism Ω
    ∀ (y : Spec (.of Λ) ⟶ V) (I J : X ≅ Y)
      (hI : I.hom ≫ g = f) (hJ : J.hom ≫ g = f)
      (A : TopologicalAbelianization (Aut (fiber x)) → TopologicalAbelianization (Aut (fiber y))),
    let Ibar := coefficientBaseChangeSchemeIso b f g I hI
    let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
    ∀ (tI : fiber (x ≫ Ibar.hom) ≅ fiber y) (tJ : fiber (x ≫ Jbar.hom) ≅ fiber y),
      3 ≤ Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme)) →
      (∀ z, geometricAbelianMap x y Ibar.hom tI z = A z) →
      (∀ z, geometricAbelianMap x y Jbar.hom tJ z = A z) → I = J := by
  intro f b U V hU hCompact hV hA hSep x y I J hI hJ A Ibar Jbar tI tJ hCard hAI hAJ
  let Cbar := pullback b c
  let cbar := pullback.fst b c
  let jbar := coefficientModelMap b c j
  let : IsIntegral Cbar :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) b (pullback.snd b c) cbar
      (IsPullback.of_hasPullback b c).flip
  let : IsProper cbar := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback b c).flip inferInstance
  let : SmoothOfRelativeDimension 1 cbar :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback b c).flip inferInstance
  let hOpen : IsOpenImmersion jbar :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback b c j).flip inferInstance
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M : CurveModel K Cbar.functionField := literalCurveModel cbar
  let : IsCurveOver K Cbar.functionField := (literalCurveModel_functionField_properties cbar).1
  have hj : DenseRange jbar :=
    jbar.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jbar
  have hb : jbar ≫ M.toBase = pullback.fst b f := pullback.lift_fst _ _ _
  let e := jbar.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra Cbar.functionField U.functionField := e.toRingHom.toAlgebra
  have heField : algebraMap Cbar.functionField U.functionField =
      (jbar.functionFieldMap hj).comp M.ffEquiv.toRingHom := rfl
  let : Algebra Cbar.functionField Ω :=
    ((algebraMap U.functionField Ω).comp e.toRingHom).toAlgebra
  let : IsScalarTower Cbar.functionField U.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  have heΩ : (algebraMap Cbar.functionField Ω).comp e.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap U.functionField Ω) := by
    apply RingHom.ext
    intro a
    change algebraMap U.functionField Ω (e (e.symm a)) = algebraMap U.functionField Ω a
    rw [e.apply_symm_apply]
  let : Algebra.IsSeparable Cbar.functionField Ω :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω) heΩ
  let : IsSepClosure Cbar.functionField Ω := ⟨inferInstance, inferInstance⟩
  let : Algebra K Ω :=
    ((algebraMap Cbar.functionField Ω).comp (algebraMap K Cbar.functionField)).toAlgebra
  let : IsScalarTower K Cbar.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let (v : M.openBoundaryPlaces jbar) : Algebra v.val.toValuationSubring Ω :=
    Algebra.ofSubsemiring v.val.toValuationSubring
  let (v : M.openBoundaryPlaces jbar) :
      IsScalarTower v.val.toValuationSubring Cbar.functionField Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let (v : M.openBoundaryPlaces jbar) : IsScalarTower K v.val.toValuationSubring Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap K Ω a =
      algebraMap Cbar.functionField Ω (algebraMap K Cbar.functionField a)
    exact IsScalarTower.algebraMap_apply K Cbar.functionField Ω a
  choose Q hQ using fun v : M.openBoundaryPlaces jbar => by
    let : Nontrivial (normalizationCommAlgCat v.val.toValuationSubring Ω) :=
      (inferInstance : Nontrivial (integralClosure v.val.toValuationSubring Ω))
    exact Ideal.exists_maximal (normalizationCommAlgCat v.val.toValuationSubring Ω)
  let (v : M.openBoundaryPlaces jbar) : (Q v).IsMaximal := hQ v
  let B := (Set.range jbar)ᶜ
  have hgen : genericPoint Cbar ∈ Set.range jbar :=
    ((genericPoint_spec Cbar).mem_open_set_iff jbar.isOpenEmbedding.isOpen_range).mpr
      ⟨jbar (genericPoint U), Set.mem_univ _, Set.mem_range_self _⟩
  let toClosed (z : B) : {z : closedPoints M.C // z.val ∉ Set.range jbar} :=
    ⟨⟨z.val, isClosed_singleton_of_ne_genericPoint cbar z.val
      (fun h => z.property (h.symm ▸ hgen))⟩, z.property⟩
  let eB : B ≃ {z : closedPoints M.C // z.val ∉ Set.range jbar} :=
    { toFun := toClosed
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let r := M.placeEquiv.symm.subtypeEquivOfSubtype
    (p := fun z : closedPoints M.C => z.val ∉ Set.range jbar)
  have hthree : 3 ≤ Nat.card (M.openBoundaryPlaces jbar) :=
    (Nat.card_congr (r.trans eB.symm)).symm ▸ hCard
  let hOpenModel : IsOpenImmersion
      (show (pullback (Spec.algebraMap k K) f : Scheme) ⟶ M.C from jbar) := hOpen
  have h := originalSchemeIso_eq_of_geometricAbelianAction_eq k K f g M jbar hj hb heField
    Q hthree y I J hI hJ A
  exact h tI tJ hAI hAJ

end AnabelianGeometry.ArithmeticIsomorphisms
