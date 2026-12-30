/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepOriginalGeometricAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.EtaleMixedCurveType
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.EtaleMixedOpenCurveReconstruction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepAffineReconstruction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Three-step reconstruction for every hyperbolic type -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.FiniteField EtaleFundamentalGroups.Tame
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Every marked three-step outer class over a finitely generated field
of characteristic zero has the geometric abelian action of a unique
isomorphism of the curves when the source is hyperbolic. The once-punctured
elliptic case uses the nonempty boundary to pass to the affine theorem. -/
theorem finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic
    (k : Type) [Field k] [CharZero k] [Field.FG k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens)
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty) :
    let K := AlgebraicClosure k
    let _ : Nonempty U := hU.to_subtype
    let _ : Nonempty V := hV.to_subtype
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
    let _ : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
    let _ : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
    let _ : IsNoetherian (U : Scheme) := LocallyOfFiniteType.isNoetherian U.ι
    let _ : IsNoetherian (V : Scheme) := LocallyOfFiniteType.isNoetherian V.ι
    let f := U.ι ≫ c
    let g := V.ι ≫ d
    let b := Spec.algebraMap k K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c U.ι
    let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d V.ι
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure (U : Scheme).functionField
    let Λ := SeparableClosure (V : Scheme).functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntXbar
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntYbar
    let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
    let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
    let x := Xbar.genericExtensionMorphism Ω
    let y := Ybar.genericExtensionMorphism Λ
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    ∀ Ψ : OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
        (arithmeticThreeStepProjection q).toMonoidHom,
    ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z =
            geometricAbelianActionOfThreeStepOuter k K f g x y sigma Ψ z := by
  intro K hUnonempty hVnonempty hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ p q
    hHyper sigma hPrimes Ψ
  by_cases hType : (SmoothProperCurve.geometricGenus k c,
      Nat.card (GeometricBoundaryPoint k K c U.ι)) = (1, 1)
  · have hCard : Nat.card (GeometricBoundaryPoint k K c U.ι) = 1 := congrArg Prod.snd hType
    have hBoundary : Nonempty (GeometricBoundaryPoint k K c U.ι) :=
      (Nat.card_pos_iff.mp (hCard.symm ▸ (by decide : 0 < (1 : ℕ)))).1
    have hAffine := etaleMixedOuter_affine_of_nonempty_boundary
      k c d U.ι V.ι x₀ y₀ hHyper hBoundary sigma hPrimes
      (OuterEquiv.mixedOfThreeStep sigma p q Ψ)
    have : IsAffine U := hAffine.1
    have : IsAffine V := hAffine.2
    exact finitelyGeneratedEtaleThreeStepAffineCurveReconstruction
      k c d U V hU hV hHyper sigma hPrimes Ψ
  · exact finitelyGeneratedEtaleMixedOpenCurveReconstruction k c d U V hU hV
      hHyper hType sigma hPrimes (OuterEquiv.mixedOfThreeStep sigma p q Ψ)

/-- Every three-step outer class over a finitely generated field of characteristic zero
has the geometric abelian action of a unique curve isomorphism when the hyperbolic source
has a geometric puncture. This includes type (1,1), and neither curve is assumed affine. -/
theorem finitelyGeneratedEtaleThreeStepOpenCurveReconstruction
    (k : Type) [Field k] [CharZero k] [Field.FG k] {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens)
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty) :
    let K := AlgebraicClosure k
    let _ : Nonempty U := hU.to_subtype
    let _ : Nonempty V := hV.to_subtype
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
    let _ : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
    let _ : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
    let _ : IsNoetherian (U : Scheme) := LocallyOfFiniteType.isNoetherian U.ι
    let _ : IsNoetherian (V : Scheme) := LocallyOfFiniteType.isNoetherian V.ι
    let f := U.ι ≫ c
    let g := V.ι ≫ d
    let b := Spec.algebraMap k K
    let Xbar := (pullback b f : Scheme)
    let Ybar := (pullback b g : Scheme)
    let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c U.ι
    let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d V.ι
    let M := tameGenericMarking k K f
    let N := tameGenericMarking k K g
    let Ω := SeparableClosure (U : Scheme).functionField
    let Λ := SeparableClosure (V : Scheme).functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntXbar
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntYbar
    let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
    let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
    let x := Xbar.genericExtensionMorphism Ω
    let y := Ybar.genericExtensionMorphism Λ
    let x₀ := x ≫ pullback.snd b f
    let y₀ := y ≫ pullback.snd b g
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q := arithmeticFundamentalGroupHom k K g y₀
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    Nonempty (GeometricBoundaryPoint k K c U.ι) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    ∀ Ψ : OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
        (arithmeticThreeStepProjection q).toMonoidHom,
    ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z =
            geometricAbelianActionOfThreeStepOuter k K f g x y sigma Ψ z := by
  intro K hUnonempty hVnonempty hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ p q
    hHyper _hBoundary
  exact finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic
    k c d U V hU hV hHyper

end AnabelianGeometry.ArithmeticIsomorphisms
