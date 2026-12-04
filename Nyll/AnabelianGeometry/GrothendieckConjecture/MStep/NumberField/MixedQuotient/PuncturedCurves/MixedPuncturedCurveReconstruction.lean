/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricPrimeReduction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.AlignedAbelianComparisonModulus
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.ReconstructionFromModPowerComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricBoundaryCount
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DegreeOneResidueLift
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration

/-! # Reconstruction from the marked mixed quotient over a number field -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma AnabelianGeometry.WeightFiltration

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
    let _ : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let _ : IsIntegral V := originalGeometricOpen_isIntegral k K d i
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
  intro f g b U V hSmoothC hSmoothD hC hD hU hV Ω₁ Ω₂ m₁ m₂ hΩ₁ hΩ₂ x y p q
    hCard sigma hSigma Φ hΦ
  obtain ⟨ℓ, hℓσ, hℓ⟩ := hSigma
  let τ : Set ℕ := {ℓ}
  have hτσ : τ ⊆ sigma := Set.singleton_subset_iff.mpr hℓσ
  obtain ⟨Φℓ, hΦℓ, _, hAb⟩ :=
    exists_geometricAbelianEquivOfMixed_eq_of_subset k K f g x y hτσ Φ hΦ
  obtain ⟨N, hN, hℓN, hFin₁, hFin₂, hModulus⟩ :=
    exists_alignedGeometricAbelianComparisonModulus k K c d j i hCard sigma Φ hΦ ℓ hℓ.pos
  let : Finite (abelianModPower (Aut (fiber x)) N) := hFin₁
  let : Finite (abelianModPower (Aut (fiber y)) N) := hFin₂
  obtain ⟨F, I, hI, t, hCompare⟩ :=
    exists_numberField_geometricIso_modPower_of_mixed k K c d j i hCard ℓ hℓ N hN hℓN Φℓ hΦℓ
  refine existsUnique_originalIso_of_literalGeometricAbelianComparison_modPower
    k F K c d j i hCard sigma Φ hΦ N hModulus I hI t ?_
  intro v
  let Q := QuotientGroup.mk'
    (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
  have hv :
      geometricAbelianEquivOfMixed k K f g x y τ Φℓ hΦℓ v =
        geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ v :=
    DFunLike.congr_fun hAb v
  exact (hCompare v).trans (congrArg Q hv)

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
    let _ : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let _ : IsIntegral V := originalGeometricOpen_isIntegral k K d i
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
