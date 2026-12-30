/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.GeometricOuterOfSchemeIso
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.TameGeometricOuterCharZero
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepOriginalGeometricAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepSchemeGeometricAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepActionInjectivity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.AffineCurves.NumberFieldThreeStepAffineIsom
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.EtaleThreeStepOpenCurveReconstruction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameGenericMarking
public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Three-step isomorphisms for every hyperbolic source -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.FiniteField EtaleFundamentalGroups.Tame
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- For a hyperbolic source, the curve isomorphisms
over the original field correspond bijectively to the full geometric abelian actions
induced by marked arithmetic three-step étale isomorphisms. -/
@[expose]
noncomputable def finitelyGeneratedEtaleThreeStepOpenCurveIsomEquiv_of_hyperbolic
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
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g :=
      GeometricallyIrreducible.geometricallyConnected g
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    let action := geometricAbelianActionOfThreeStepOuter k K f g x y sigma
    (Over.mk f ≅ Over.mk g) ≃ Set.range action := by
  intro K hUne hVne hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y hGi hGc
    hHyper sigma hPrime action
  let x₀ := x ≫ pullback.snd b f
  let y₀ := y ≫ pullback.snd b g
  let F := Over.forget (Spec (.of k))
  let canon (I : Over.mk f ≅ Over.mk g) :=
    threeStepOuterOfSchemeIso k f g x₀ y₀ (F.mapIso I) I.hom.w
  let Φ (I : Over.mk f ≅ Over.mk g) : Set.range action := ⟨action (canon I), canon I, rfl⟩
  refine Equiv.ofBijective Φ ⟨?_, ?_⟩
  · intro I J h
    exact geometricAbelianActionOfThreeStepOuter_schemeIso_injective
      k c d U.ι V.ι hHyper sigma (congrArg Subtype.val h)
  · rintro ⟨_, Ψ, rfl⟩
    obtain ⟨J, ⟨hJ, t, ht⟩, _⟩ :=
      finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic
        k c d U V hU hV hHyper sigma hPrime Ψ
    let I : Over.mk f ≅ Over.mk g := Over.isoMk J hJ
    refine ⟨I, Subtype.ext ?_⟩
    change action (canon I) = action Ψ
    obtain ⟨s, hs⟩ := exists_threeStepOuter_geometricAbelianAction_of_schemeIso
      k (inferInstance : Field.FG k) f g M N (F.mapIso I) I.hom.w sigma
    ext z
    exact (DFunLike.congr_fun hs z).trans
      ((DFunLike.congr_fun (geometricAbelianMap_eq_at_paths x y _ s t) z).trans (ht z))

/-- The corresponding isomorphism equivalence for the actual tame
three-step quotient, via the characteristic-zero comparison. -/
@[expose]
noncomputable def finitelyGeneratedTameThreeStepOpenCurveIsomEquiv_of_hyperbolic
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
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g :=
      GeometricallyIrreducible.geometricallyConnected g
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    let comparison := etaleTameThreeStepOuterEquivOfCharZero k K c U.ι x₀ d V.ι y₀
    let action := geometricAbelianActionOfThreeStepOuter k K f g x y sigma
    (Over.mk f ≅ Over.mk g) ≃ Set.range (action ∘ comparison.symm) := by
  intro K hUne hVne hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ hGi hGc
    hHyper sigma hPrime comparison action
  let e := finitelyGeneratedEtaleThreeStepOpenCurveIsomEquiv_of_hyperbolic
    k c d U V hU hV hHyper sigma hPrime
  exact e.trans (Set.equivOfEq (comparison.symm.surjective.range_comp action).symm)

/-- Any marked arithmetic three-step tame isomorphism gives the full geometric
abelian action of a unique curve isomorphism over the original field. -/
theorem finitelyGeneratedTameThreeStepOpenCurveReconstruction_of_hyperbolic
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
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g :=
      GeometricallyIrreducible.geometricallyConnected g
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    let comparison := etaleTameThreeStepOuterEquivOfCharZero k K c U.ι x₀ d V.ι y₀
    let action := geometricAbelianActionOfThreeStepOuter k K f g x y sigma
    ∀ Ψ, ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z = action (comparison.symm Ψ) z := by
  intro K hUne hVne hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ hGi hGc
    hHyper sigma hPrime comparison action Ψ
  exact finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic
    k c d U V hU hV hHyper sigma hPrime (comparison.symm Ψ)

/-- If the hyperbolic source has at least one puncture, the curve isomorphisms
over the original field correspond bijectively to the full geometric abelian actions
induced by marked arithmetic three-step étale isomorphisms. -/
@[expose]
noncomputable def finitelyGeneratedEtaleThreeStepOpenCurveIsomEquiv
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
    let _x₀ := x ≫ pullback.snd b f
    let _y₀ := y ≫ pullback.snd b g
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g :=
      GeometricallyIrreducible.geometricallyConnected g
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    Nonempty (GeometricBoundaryPoint k K c U.ι) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    let action := geometricAbelianActionOfThreeStepOuter k K f g x y sigma
    (Over.mk f ≅ Over.mk g) ≃ Set.range action := by
  intro K hUne hVne hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ hGi hGc
    hHyper _hBoundary
  exact finitelyGeneratedEtaleThreeStepOpenCurveIsomEquiv_of_hyperbolic
    k c d U V hU hV hHyper

/-- The corresponding isomorphism equivalence for the actual tame
three-step quotient, via the characteristic-zero comparison. -/
@[expose]
noncomputable def finitelyGeneratedTameThreeStepOpenCurveIsomEquiv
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
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g :=
      GeometricallyIrreducible.geometricallyConnected g
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    Nonempty (GeometricBoundaryPoint k K c U.ι) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    let comparison := etaleTameThreeStepOuterEquivOfCharZero k K c U.ι x₀ d V.ι y₀
    let action := geometricAbelianActionOfThreeStepOuter k K f g x y sigma
    (Over.mk f ≅ Over.mk g) ≃ Set.range (action ∘ comparison.symm) := by
  intro K hUne hVne hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ hGi hGc
    hHyper _hBoundary
  exact finitelyGeneratedTameThreeStepOpenCurveIsomEquiv_of_hyperbolic
    k c d U V hU hV hHyper

/-- Any marked arithmetic three-step tame isomorphism gives the full geometric
abelian action of a unique curve isomorphism over the original field. -/
theorem finitelyGeneratedTameThreeStepOpenCurveReconstruction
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
    let _ : GeometricallyIntegral g := GeometricallyIntegral.comp_of_isOpenImmersion V.ι d
    let _ : GeometricallyConnected g :=
      GeometricallyIrreducible.geometricallyConnected g
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    Nonempty (GeometricBoundaryPoint k K c U.ι) →
    ∀ sigma : Set ℕ, (∃ ℓ ∈ sigma, ℓ.Prime) →
    let comparison := etaleTameThreeStepOuterEquivOfCharZero k K c U.ι x₀ d V.ι y₀
    let action := geometricAbelianActionOfThreeStepOuter k K f g x y sigma
    ∀ Ψ, ∃! I : (U : Scheme) ≅ V,
      ∃ hI : I.hom ≫ g = f,
        let Ibar := coefficientBaseChangeSchemeIso b f g I hI
        ∃ t : fiber (x ≫ Ibar.hom) ≅ fiber y,
          ∀ z, geometricAbelianMap x y Ibar.hom t z = action (comparison.symm Ψ) z := by
  intro K hUne hVne hUi hVi hNC hND hNU hNV f g b Xbar Ybar hXi hYi M N Ω Λ
    hIrrX hIrrY algX algY x y x₀ y₀ hGi hGc
    hHyper _hBoundary
  exact finitelyGeneratedTameThreeStepOpenCurveReconstruction_of_hyperbolic
    k c d U V hU hV hHyper

end AnabelianGeometry.ArithmeticIsomorphisms
