/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.FinitelyGeneratedMixedPuncturedCurveReconstruction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepOriginalGeometricAction

/-! # Three-step reconstruction with at least three geometric punctures -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- For at least three geometric punctures, marked three-step outer isomorphisms
realize the full geometric abelian actions of unique curve isomorphisms. -/
theorem finitelyGeneratedThreeStepReconstruction_of_threeBoundary
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i] :
    let K := AlgebraicClosure k
    let f := j ≫ c
    let g := i ≫ d
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let _ : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    let _ : Smooth d := SmoothOfRelativeDimension.smooth 1 d
    let _ : GeometricallyIntegral c :=
      Smooth.geometricallyIntegral_of_geometricallyConnected c
    let _ : GeometricallyIntegral d :=
      Smooth.geometricallyIntegral_of_geometricallyConnected d
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let y := V.genericExtensionMorphism Ω₂
    let p := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let q := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    (3 ≤ Nat.card ((Set.range (coefficientModelMap b c j))ᶜ :
      Set ↥(pullback b c : Scheme))) →
    ∀ (sigma : Set ℕ), (∃ ℓ ∈ sigma, ℓ.Prime) →
      ∀ (Ψ : OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
          (arithmeticThreeStepProjection q).toMonoidHom),
      ∃! I : X ≅ Y,
        ∃ hI : I.hom ≫ g = f,
          let Ibar := coefficientBaseChangeSchemeIso b f g I hI
          ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ v,
            geometricAbelianMap x y Ibar.hom t v =
              geometricAbelianActionOfThreeStepOuter k K f g x y sigma Ψ v := by
  intro K f g b U V hSmoothC hSmoothD hC hD hU hV Ω₁ Ω₂ m₁ m₂ hIrrU hIrrV hΩ₁ hΩ₂ x y p q
    hCard sigma hSigma Ψ
  induction Ψ using Quotient.inductionOn with
  | h Φ =>
    change ∃! I : X ≅ Y, ∃ hI : I.hom ≫ g = f,
      let Ibar := coefficientBaseChangeSchemeIso b f g I hI
      ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ v,
        geometricAbelianMap x y Ibar.hom t v =
          geometricAbelianActionOfThreeStepOuter k K f g x y sigma (OuterEquiv.mk Φ) v
    rw [geometricAbelianActionOfThreeStepOuter_mk]
    exact finitelyGeneratedMixedCurveReconstruction_of_isSepClosure k K c d j i hCard sigma hSigma
      (mixedEquivOfThreeStep sigma p q Φ.val Φ.property)
      (mixedEquivOfThreeStep_over_base sigma p q Φ.val Φ.property)

/-- The number-field entry for the same construction. -/
alias numberFieldThreeStepReconstruction_of_threeBoundary :=
  finitelyGeneratedThreeStepReconstruction_of_threeBoundary

end AnabelianGeometry.ArithmeticIsomorphisms
