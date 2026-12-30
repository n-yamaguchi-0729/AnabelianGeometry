/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.UniqueOriginalCurveIsomorphismDescent

/-! # The number-field conclusion from comparison modulo the chosen power -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- At the original aligned markings, a finite-model lift agreeing modulo the
comparison power gives the unique coefficient-linear isomorphism realizing
the specified mixed map on the full geometric abelianization. -/
theorem existsUnique_originalIso_of_literalGeometricAbelianComparison_modPower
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
      (N : ℕ),
    let A := geometricAbelianEquivOfMixed k K f g x y sigma E hE
    let P := QuotientGroup.mk'
      (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
    (∀ (J : U ≅ V) (_hJ : J.hom ≫ pullback.fst b g = pullback.fst b f)
      (s : fiber (x ≫ J.hom) ≅ fiber y),
      (∀ v, P (geometricAbelianMap x y J.hom s v) = P (A v)) →
      ∀ v, geometricAbelianMap x y J.hom s v = A v) →
    ∀ (I : pullback (Spec.algebraMap k L) f ≅ pullback (Spec.algebraMap k L) g)
      (hI : I.hom ≫ pullback.fst (Spec.algebraMap k L) g = pullback.fst (Spec.algebraMap k L) f),
    let B := constantCoverIsoScalarExtension k L K f g I hI
    ∀ (t : fiber (x ≫ B.hom) ≅ fiber y),
      (∀ v, P (geometricAbelianMap x y B.hom t v) = P (A v)) →
      ∃! J : X ≅ Y, ∃ hJ : J.hom ≫ g = f,
        let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
        ∃ s : fiber (x ≫ Jbar.hom) ≅ fiber y, ∀ v,
          geometricAbelianMap x y Jbar.hom s v =
            geometricAbelianEquivOfMixed k K f g x y sigma E hE v := by
  intro f g b U V hU hV hirU hirV hcU hcV Ω₁ Ω₂ m₁ m₂ hAlg₁ hAlg₂ x y p q hHyper
    sigma E hE N A P hModulus I hI B t hMod
  have hB : B.hom ≫ pullback.fst b g = pullback.fst b f :=
    constantCoverIsoScalarExtension_hom_base k L K f g I hI
  have hCompare : ∀ v, geometricAbelianMap x y B.hom t v = A v :=
    hModulus B hB t hMod
  exact existsUnique_originalIso_of_literalGeometricAbelianComparison
    k L K c d j i hHyper sigma E hE I hI t hCompare

end AnabelianGeometry.ArithmeticIsomorphisms
