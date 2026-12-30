/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.FinitelyGeneratedMixedPuncturedCurveReconstruction
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient

/-! # Full metabelian actions over finitely generated fields of characteristic zero -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Every marked metabelian isomorphism of hyperbolic curves outside type
(1,1) determines a unique base-field isomorphism with its specified action
on the full geometric abelianization, for the given separable closure. -/
theorem finitelyGeneratedMetabelianCurveReconstruction_of_isSepClosure
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K] [Algebra k K]
    [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i] :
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
    let r := Nat.card ((Set.range (coefficientModelMap b c j))ᶜ :
      Set ↥(pullback b c : Scheme))
    (2 < 2 * SmoothProperCurve.geometricGenus k c + r) →
    (SmoothProperCurve.geometricGenus k c, r) ≠ (1, 1) →
    ∀ (e : ArithmeticMetabelianQuotient p.ker ≃ₜ* ArithmeticMetabelianQuotient q.ker)
      (he : ∀ z, arithmeticMetabelianProjection q (e z) = arithmeticMetabelianProjection p z),
      ∃! I : X ≅ Y,
        ∃ hI : I.hom ≫ g = f,
          let Ibar := coefficientBaseChangeSchemeIso b f g I hI
          ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ v,
            geometricAbelianMap x y Ibar.hom t v =
              geometricAbelianEquivOfMixed k K f g x y Set.univ
                (mixedEquivOfMetabelian Set.univ p q e he)
                (mixedEquivOfMetabelian_over_base Set.univ p q e he) v := by
  intro f g b U V hSmoothC hSmoothD hC hD hU hV Ω₁ Ω₂ m₁ m₂ hIrrU hIrrV hΩ₁ hΩ₂ x y p q
    r hHyper hExc e he
  exact finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure
    k K c d j i hHyper hExc Set.univ ⟨2, Set.mem_univ _, Nat.prime_two⟩
    (mixedEquivOfMetabelian Set.univ p q e he)
    (mixedEquivOfMetabelian_over_base Set.univ p q e he)

/-- The same full metabelian action over the standard algebraic closure. -/
theorem finitelyGeneratedMetabelianCurveReconstruction
    (k : Type) [Field k] [CharZero k] [Field.FG k] :
    type_of% (@finitelyGeneratedMetabelianCurveReconstruction_of_isSepClosure k
      (AlgebraicClosure k) _ _ _ _ _ _ _ _) :=
  @finitelyGeneratedMetabelianCurveReconstruction_of_isSepClosure k
    (AlgebraicClosure k) _ _ _ _ _ _ _ _

/-- The full metabelian comparison over a number field with a chosen
separable closure. -/
theorem numberFieldMetabelianCurveReconstruction_of_isSepClosure
    (k K : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedMetabelianCurveReconstruction_of_isSepClosure k K _ _ _) :=
  @finitelyGeneratedMetabelianCurveReconstruction_of_isSepClosure k K _ _ _

/-- The full metabelian comparison over a number field with its
standard algebraic closure. -/
theorem numberFieldMetabelianCurveReconstruction (k : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedMetabelianCurveReconstruction k _ _ _) :=
  @finitelyGeneratedMetabelianCurveReconstruction k _ _ _

end AnabelianGeometry.ArithmeticIsomorphisms
