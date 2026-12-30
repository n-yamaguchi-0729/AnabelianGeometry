/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricOpenIsomorphismModulus
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianActionDescent
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart

/-! # Choose the comparison modulus on the original aligned abelianizations -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The actual modulus works at the selected arithmetic markings and can be
chosen before the finite-model lift. Agreement of that lift on the original
geometric quotient modulo this power proves agreement on all elements. -/
theorem exists_alignedGeometricAbelianComparisonModulus
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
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
    let _ : IsIntegral U := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K c j
    let _ : IsIntegral V := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K d i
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
      (hE : ∀ z, arithmeticProjection sigma q (E z) = arithmeticProjection sigma p z),
    ∀ m : ℕ, 0 < m →
      ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ Finite (abelianModPower (Aut (fiber x)) n) ∧
        Finite (abelianModPower (Aut (fiber y)) n) ∧
        ∀ (I : U ≅ V) (_hI : I.hom ≫ pullback.fst b g = pullback.fst b f)
          (t : fiber (x ≫ I.hom) ≅ fiber y),
          let e := QuotientGroup.mk'
            (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) n).range
          (∀ a, e (geometricAbelianMap x y I.hom t a) =
            e (geometricAbelianEquivOfMixed k K f g x y sigma E hE a)) →
          ∀ a, geometricAbelianMap x y I.hom t a =
            geometricAbelianEquivOfMixed k K f g x y sigma E hE a := by
  intro f g b U V hU hV Ω₁ Ω₂ m₁ m₂ hAlg₁ hAlg₂ x y p q hHyper sigma E hE m hm
  let : QuasiCompact f := quasiCompact_of_compactSpace f
  let : QuasiCompact g := quasiCompact_of_compactSpace g
  let : CompactSpace U := inferInstanceAs (CompactSpace (pullback b f : Scheme))
  let : CompactSpace V := inferInstanceAs (CompactSpace (pullback b g : Scheme))
  exact exists_geometricOpenCurveIso_comparisonModulus c d j i b hHyper x y
    (fun a ↦ geometricAbelianEquivOfMixed k K f g x y sigma E hE a) m hm

end AnabelianGeometry.ArithmeticIsomorphisms
