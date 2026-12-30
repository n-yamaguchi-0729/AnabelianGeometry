/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GeometricGaloisDescent
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.FinitelyGeneratedMixedPuncturedCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.PrimeValuationResidueLift
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration
public import Nyll.ProCGroups.Abelian.AbelianModPower

/-! # Reconstruction from the marked mixed quotient over a number field -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma AnabelianGeometry.WeightFiltration

open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- Construct a finite-field-of-definition isomorphism whose geometric
abelian action agrees with the input mixed map modulo the prescribed power. -/
theorem exists_numberField_geometricIso_modPower_of_mixed
    (k K : Type) [Field k] [NumberField k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i] :
    let f := j ≫ c
    let g := i ≫ d
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    let hU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let hV : IsIntegral V := originalGeometricOpen_isIntegral k K d i
    let Ω₁ := SeparableClosure X.functionField
    let Ω₂ := SeparableClosure Y.functionField
    let m₁ := tameGenericMarking k K f
    let m₂ := tameGenericMarking k K g
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hU
    let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hV
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let y := V.genericExtensionMorphism Ω₂
    let p₁ := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let p₂ := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let B₁ := {z : (pullback b c : Scheme) // z ∉ Set.range (coefficientModelMap b c j)}
    (3 ≤ Nat.card B₁) →
    ∀ (ℓ : ℕ) (_hℓ : ℓ.Prime) (N : ℕ) (_hN : 0 < N) (_hℓN : ℓ ∣ N),
    ∀ [Finite (abelianModPower (Aut (fiber x)) N)] [Finite (abelianModPower (Aut (fiber y)) N)],
    let tau : Set ℕ := {ℓ}
    ∀ (Φ : ArithmeticQuotient tau p₁.ker ≃ₜ* ArithmeticQuotient tau p₂.ker)
      (hΦ : ∀ z, arithmeticProjection tau p₂ (Φ z) = arithmeticProjection tau p₁ z),
      ∃ (F : FiniteGaloisIntermediateField k K),
        let bF := Spec.algebraMap k F
        ∃ (I : pullback bF f ≅ pullback bF g)
          (hI : I.hom ≫ pullback.fst bF g = pullback.fst bF f),
        let J := constantCoverIsoScalarExtension k F K f g I hI
        ∃ t : fiber (x ≫ J.hom) ≅ fiber y, ∀ v,
          let q := QuotientGroup.mk'
            (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
          q (geometricAbelianMap x y J.hom t v) =
            q (geometricAbelianEquivOfMixed k K f g x y tau Φ hΦ v) := by
  exact exists_finitelyGenerated_geometricIso_modPower_of_mixed k K c d j i

end AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Over a number field, an isomorphism of marked mixed quotients over the
absolute Galois group induces the full geometric abelian action of a unique
isomorphism of the curves, when the first curve has at least three punctures. -/
theorem numberFieldMixedCurveReconstruction_of_isSepClosure
    (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K]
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
    (3 ≤ Nat.card ((Set.range (coefficientModelMap b c j))ᶜ :
      Set ↥(pullback b c : Scheme))) →
    ∀ (sigma : Set ℕ), (∃ ℓ ∈ sigma, ℓ.Prime) →
      ∀ (Φ : ArithmeticQuotient sigma p.ker ≃ₜ* ArithmeticQuotient sigma q.ker)
        (hΦ : ∀ z, arithmeticProjection sigma q (Φ z) = arithmeticProjection sigma p z),
      ∃! I : X ≅ Y,
        ∃ hI : I.hom ≫ g = f,
          let Ibar := coefficientBaseChangeSchemeIso b f g I hI
          ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ v,
            geometricAbelianMap x y Ibar.hom t v =
              geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ v := by
  exact finitelyGeneratedMixedCurveReconstruction_of_isSepClosure k K c d j i

/-- Over a number field, an isomorphism of marked mixed quotients over the
absolute Galois group induces the full geometric abelian action of a unique
isomorphism of the curves, when the first curve has at least three punctures. -/
theorem numberFieldMixedCurveReconstruction
    (k : Type) [Field k] [NumberField k]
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
      ∀ (Φ : ArithmeticQuotient sigma p.ker ≃ₜ* ArithmeticQuotient sigma q.ker)
        (hΦ : ∀ z, arithmeticProjection sigma q (Φ z) = arithmeticProjection sigma p z),
      ∃! I : X ≅ Y,
        ∃ hI : I.hom ≫ g = f,
          let Ibar := coefficientBaseChangeSchemeIso b f g I hI
          ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ v,
            geometricAbelianMap x y Ibar.hom t v =
              geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ v := by
  exact numberFieldMixedCurveReconstruction_of_isSepClosure k (AlgebraicClosure k) c d j i

end AnabelianGeometry.ArithmeticIsomorphisms
