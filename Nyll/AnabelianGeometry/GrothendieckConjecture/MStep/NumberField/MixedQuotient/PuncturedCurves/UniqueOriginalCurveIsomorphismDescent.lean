/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.OriginalCurveIsomorphismDescent
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.OriginalCurveIsomorphismUniqueness

/-! # Uniqueness for an already compared finite-model lift -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- After a finite model has the full literal geometric abelian action,
exactly one original coefficient-linear isomorphism realizes that action. -/
theorem existsUnique_originalIso_of_literalGeometricAbelianComparison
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
      ∃! J : X ≅ Y, ∃ hJ : J.hom ≫ g = f,
        let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
        ∃ s : fiber (x ≫ Jbar.hom) ≅ fiber y, ∀ v,
          geometricAbelianMap x y Jbar.hom s v =
            geometricAbelianEquivOfMixed k K f g x y sigma E hE v := by
  intro f g b U V hU hV hirU hirV hcU hcV Ω₁ Ω₂ m₁ m₂ hAlg₁ hAlg₂ x y p q hHyper
    sigma E hE I hI t hCompare
  have hDesc := exists_originalIso_of_literalGeometricAbelianComparison k L K c d j i
  obtain ⟨J, hJ, hSame⟩ := hDesc hHyper sigma E hE I hI t hCompare
  let A (v : TopologicalAbelianization (Aut (fiber x))) :=
    geometricAbelianEquivOfMixed k K f g x y sigma E hE v
  let Ibar := constantCoverIsoScalarExtension k L K f g I hI
  let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
  have hTransfer (B : U ≅ V) (hB : B = Ibar) :
      ∃ s : fiber (x ≫ B.hom) ≅ fiber y, ∀ v,
        geometricAbelianMap x y B.hom s v = A v := by
    subst B
    exact ⟨t, hCompare⟩
  obtain ⟨s, hs⟩ := hTransfer Jbar hSame
  refine ⟨J, ⟨hJ, s, hs⟩, ?_⟩
  intro J' hJ'
  obtain ⟨hJ', s', hs'⟩ := hJ'
  exact originalSchemeIso_eq_of_literalGeometricAbelianAction_eq (K := K) (Ω := Ω₁) (Λ := Ω₂)
    c j g x y J' J hJ' hJ A s' s hHyper hs' hs

end AnabelianGeometry.ArithmeticIsomorphisms
