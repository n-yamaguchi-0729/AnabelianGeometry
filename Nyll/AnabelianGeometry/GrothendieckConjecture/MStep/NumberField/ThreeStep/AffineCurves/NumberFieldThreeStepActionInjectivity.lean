/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.CharacteristicZeroCurveIsomMaps
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepSchemeGeometricAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.OriginalCurveIsomorphismUniqueness
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AffineGeometricCurveNumerics

/-! # Uniqueness from the full abelian action for all hyperbolic curves -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian AnabelianGeometry.FiniteField

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A coefficient-linear isomorphism from any hyperbolic curve is determined
by its action on the entire literal geometric abelianization. This includes
the case of empty geometric boundary. -/
theorem originalSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic
    {k K Ω Λ : Type} [Field k] [Field K] [Algebra k K] [CharZero K] [IsAlgClosed K]
    [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    {C X Y : Scheme} [IsIntegral C] (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j] (g : Y ⟶ Spec (.of k)) :
    let f := j ≫ c
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [IsIntegral U],
    have _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U inferInstance
    ∀ [Algebra U.functionField Ω],
    let x := U.genericExtensionMorphism Ω
    ∀ (y : Spec (.of Λ) ⟶ V) (I J : X ≅ Y)
      (hI : I.hom ≫ g = f) (hJ : J.hom ≫ g = f)
      (A : TopologicalAbelianization (Aut (fiber x)) → TopologicalAbelianization (Aut (fiber y))),
    let Ibar := coefficientBaseChangeSchemeIso b f g I hI
    let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
    ∀ (tI : fiber (x ≫ Ibar.hom) ≅ fiber y) (tJ : fiber (x ≫ Jbar.hom) ≅ fiber y),
      0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k K c j) : ℤ) →
      (∀ z, geometricAbelianMap x y Ibar.hom tI z = A z) →
      (∀ z, geometricAbelianMap x y Jbar.hom tJ z = A z) → I = J := by
  intro f b U V hU hSpaceU hA x y I J hI hJ A Ibar Jbar tI tJ hHyper hAI hAJ
  have : Nonempty X := ⟨(x ≫ pullback.snd b f) (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral X := isIntegral_of_isOpenImmersion j
  have hNum : 2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card (GeometricBoundaryPoint k K c j) := by omega
  rw [geometricBoundaryPoint_card_eq_literalComplement k K c j] at hNum
  exact originalSchemeIso_eq_of_literalGeometricAbelianAction_eq (K := K)
    c j g x y I J hI hJ A tI tJ hNum hAI hAJ

/-- The entire geometric abelian action of an actual three-step outer
class distinguishes all linear isomorphisms from a hyperbolic curve. -/
theorem geometricAbelianActionOfThreeStepOuter_schemeIso_injective
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C D X Y : Scheme} [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [CompactSpace Y] [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    [GeometricallyConnected (i ≫ d)] :
    let K := AlgebraicClosure k
    let b := Spec.algebraMap k K
    let f := j ≫ c
    let g := i ≫ d
    let U := pullback b f
    let V := pullback b g
    let _ : IsIntegral U := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K c j
    let _ : IsIntegral V := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K d i
    let m := tameGenericMarking k K f
    let n := tameGenericMarking k K g
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := m.fieldAlgebra
    let _ : Algebra V.functionField Λ := n.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    (0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) →
    ∀ sigma : Set ℕ,
      Function.Injective (fun I : Over.mk f ≅ Over.mk g =>
        geometricAbelianActionOfThreeStepOuter k K f g x y sigma
          (threeStepOuterOfSchemeIso k f g (x ≫ pullback.snd b f) (y ≫ pullback.snd b g)
            ((Over.forget _).mapIso I) I.hom.w)) := by
  intro K b f g U V hU hV m n Ω Λ algX algY x y hHyper sigma I J h
  let F := Over.forget (Spec (.of k))
  let I₀ := F.mapIso I
  let J₀ := F.mapIso J
  have hI : I₀.hom ≫ g = f := I.hom.w
  have hJ : J₀.hom ≫ g = f := J.hom.w
  have hfg : Field.FG k := inferInstance
  obtain ⟨tI, hAI⟩ :=
    exists_threeStepOuter_geometricAbelianAction_of_schemeIso k hfg f g m n I₀ hI sigma
  obtain ⟨tJ, hAJ⟩ :=
    exists_threeStepOuter_geometricAbelianAction_of_schemeIso k hfg f g m n J₀ hJ sigma
  have hAb := congrArg
    (fun e => ContinuousMonoidHom.ofClass e) h
  have hEq := hAI.symm.trans (hAb.trans hAJ)
  let A := geometricAbelianMap x y (coefficientBaseChangeSchemeIso b f g I₀ hI).hom tI
  have hIso := originalSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic c j g
    y I₀ J₀ hI hJ A tI tJ hHyper (fun _ => rfl) (fun z => DFunLike.congr_fun hEq.symm z)
  apply Iso.ext
  apply F.map_injective
  exact congrArg Iso.hom hIso

end AnabelianGeometry.ArithmeticIsomorphisms
