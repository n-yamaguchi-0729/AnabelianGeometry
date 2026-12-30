/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AffineGeometricCurveNumerics
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedOuterGeometricAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.FinitelyGeneratedMixedPuncturedCurveReconstruction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Mixed reconstruction over finitely generated characteristic-zero fields -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.FiniteField EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Every marked mixed outer isomorphism over a finitely generated
characteristic-zero field induces the geometric abelian action of a
unique curve isomorphism if the source is hyperbolic of type other
than (1,1). The opens may be the whole proper curves. -/
theorem finitelyGeneratedEtaleMixedOpenCurveReconstruction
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
    (SmoothProperCurve.geometricGenus k c, Nat.card (GeometricBoundaryPoint k K c U.ι)) ≠
      (1, 1) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    ∀ Ψ : OuterEquiv (arithmeticProjection sigma p).toMonoidHom
        (arithmeticProjection sigma q).toMonoidHom,
    ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z =
            geometricAbelianActionOfMixedOuter k K f g x y sigma Ψ z := by
  intro K hUnonempty hVnonempty hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ p q
    hHyper hExc sigma hPrimes Ψ
  have : GeometricallyConnected c :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  have : GeometricallyConnected d :=
    AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible d
  have hCard : Nat.card (GeometricBoundaryPoint k K c U.ι) =
      Nat.card ((Set.range (coefficientModelMap b c U.ι))ᶜ : Set ↥(pullback b c : Scheme)) :=
    geometricBoundaryPoint_card_eq_literalComplement k K c U.ι
  rw [hCard] at hHyper hExc
  have hHyper' : 2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card ((Set.range (coefficientModelMap b c U.ι))ᶜ : Set ↥(pullback b c : Scheme)) := by
    omega
  induction Ψ using Quotient.inductionOn with
  | h Φ =>
    exact finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure
      k K c d U.ι V.ι hHyper' hExc sigma hPrimes Φ.val Φ.property

/-- For the twice-punctured elliptic type, every marked mixed outer
isomorphism over a finitely generated characteristic-zero field induces
the geometric abelian action of a unique isomorphism of the opens. -/
theorem finitelyGeneratedEtaleMixedOpenCurveReconstruction_of_type_one_two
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
    (SmoothProperCurve.geometricGenus k c, Nat.card (GeometricBoundaryPoint k K c U.ι)) =
      (1, 2) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    ∀ Ψ : OuterEquiv (arithmeticProjection sigma p).toMonoidHom
        (arithmeticProjection sigma q).toMonoidHom,
    ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z =
            geometricAbelianActionOfMixedOuter k K f g x y sigma Ψ z := by
  intro K hUnonempty hVnonempty hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ p q
    hType sigma hPrimes Ψ
  have hg : SmoothProperCurve.geometricGenus k c = 1 := congrArg Prod.fst hType
  have hr : Nat.card (GeometricBoundaryPoint k K c U.ι) = 2 := congrArg Prod.snd hType
  exact finitelyGeneratedEtaleMixedOpenCurveReconstruction k c d U V hU hV
    (by rw [hg, hr]; decide)
    (fun h => (by decide : (1, 2) ≠ ((1, 1) : ℕ × ℕ)) (hType.symm.trans h)) sigma hPrimes Ψ

end AnabelianGeometry.ArithmeticIsomorphisms
