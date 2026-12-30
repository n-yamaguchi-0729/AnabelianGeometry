/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.OriginalCurveIsomorphismUniqueness
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.SelectedMarkingAbelianCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Effective descent from the full abelian action on the literal geometric opens -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open ProCGroups.Abelian
open EtaleFundamentalGroups.Tame ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A specified finite-model lift with the full abelian action of the
original mixed arithmetic equivalence descends to the original open curves.
Both actions use the literal geometric points of the selected arithmetic markings. -/
theorem exists_originalIso_of_literalGeometricAbelianComparison
    (k L K : Type) [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra L K] [Algebra k K] [IsScalarTower k L K]
    [FiniteDimensional k L] [_root_.IsGalois k L] [IsSepClosure k K] [Normal k K]
    [CharZero K] [IsAlgClosed K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y] [CompactSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) [IsOpenImmersion j] (i : Y ⟶ D) [IsOpenImmersion i] :
    let f := j ≫ c
    let g := i ≫ d
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let hU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hV
    let _ : ConnectedSpace U := IrreducibleSpace.connectedSpace U
    let _ : ConnectedSpace V := IrreducibleSpace.connectedSpace V
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let y := V.genericExtensionMorphism Ω₂
    let p := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    (2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme))) →
    ∀ (sigma : Set ℕ) (E : ArithmeticQuotient sigma p.ker ≃ₜ* ArithmeticQuotient sigma q.ker)
      (hE : ∀ z, arithmeticProjection sigma q (E z) = arithmeticProjection sigma p z)
      (I : pullback (Spec.algebraMap k L) f ≅ pullback (Spec.algebraMap k L) g)
      (hI : I.hom ≫ pullback.fst (Spec.algebraMap k L) g = pullback.fst (Spec.algebraMap k L) f)
      (t : fiber (x ≫ (constantCoverIsoScalarExtension k L K f g I hI).hom) ≅ fiber y),
      (∀ v, geometricAbelianMap x y (constantCoverIsoScalarExtension k L K f g I hI).hom t v =
        geometricAbelianEquivOfMixed k K f g x y sigma E hE v) →
      ∃ (J : X ≅ Y) (hJ : J.hom ≫ g = f),
        coefficientBaseChangeSchemeIso b f g J hJ =
          constantCoverIsoScalarExtension k L K f g I hI := by
  intro f g b U V hU hV hirU hirV hcU hcV Ω₁ Ω₂ m₁ m₂ hAlg₁ hAlg₂ x y p q hHyper
    sigma E hE I hI t hCompare
  let : Surjective f := ⟨fun u ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ u⟩⟩
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion j c
  let : GeometricallyConnected f :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible f
  have hX (σ : Gal(K/k)) (s : fiber (x ≫ (coefficientBaseChangeIso k K f σ).hom) ≅ fiber x) z :
      geometricAbelianMap x x (coefficientBaseChangeIso k K f σ).hom s z =
        geometricAbelianGaloisAction k K X f x σ⁻¹ z :=
    geometricAbelianMap_of_tameGenericMarking k K f m₁ σ s z
  have hY (σ : Gal(K/k)) (s : fiber (y ≫ (coefficientBaseChangeIso k K g σ).hom) ≅ fiber y) z :
      geometricAbelianMap y y (coefficientBaseChangeIso k K g σ).hom s z =
        geometricAbelianGaloisAction k K Y g y σ⁻¹ z :=
    geometricAbelianMap_of_tameGenericMarking k K g m₂ σ s z
  obtain ⟨F, hF, hKF, hCurve, M, jbar, hOpen, hb, hNum⟩ :=
    exists_hyperbolicCurveModel_of_literalGeometricOpen k K c j hHyper
  exact exists_originalIso_of_geometricAbelianComparison
    k L K f g M jbar hb hNum x y I hI t hX hY sigma E hE hCompare

end AnabelianGeometry.ArithmeticIsomorphisms
