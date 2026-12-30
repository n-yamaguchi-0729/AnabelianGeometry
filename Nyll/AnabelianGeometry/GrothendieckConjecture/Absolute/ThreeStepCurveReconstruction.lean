/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.ThreeStepComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.ThreeStep.EtaleThreeStepOpenCurveReconstruction
public import Nyll.SchemeTheory.FunctionFields.GeometricallyConnectedOpen

/-! # Absolute three-step reconstruction, including once-punctured elliptic curves -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.Absolute

/-- For every hyperbolic source the unmarked three-step isomorphism
determines its arithmetic comparison. The induced geometric abelian
action after changing the base is realized by a unique isomorphism
of the open curves. -/
theorem threeStepCurveReconstruction
    (k l : Type) [Field k] [Field l] [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    {C D : Scheme} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of l))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (U : C.Opens) (V : D.Opens)
    (hU : (U : Set C).Nonempty) (hV : (V : Set D).Nonempty)
    {Ξ : Type} [Field Ξ] [IsSepClosed Ξ] (y₀ : Spec (.of Ξ) ⟶ (V : Scheme)) :
    let K := AlgebraicClosure k
    let L := AlgebraicClosure l
    let _ : Nonempty U := hU.to_subtype
    let _ : Nonempty V := hV.to_subtype
    let _ : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
    let _ : IsIntegral V := isIntegral_of_isOpenImmersion V.ι
    let _ : IsNoetherian C := LocallyOfFiniteType.isNoetherian c
    let _ : IsNoetherian D := LocallyOfFiniteType.isNoetherian d
    let _ : IsNoetherian (U : Scheme) := LocallyOfFiniteType.isNoetherian U.ι
    let _ : IsNoetherian (V : Scheme) := LocallyOfFiniteType.isNoetherian V.ι
    let f := U.ι ≫ c
    let g₀ := V.ι ≫ d
    let b := Spec.algebraMap k K
    let Xbar := (pullback b f : Scheme)
    let hIntXbar : IsIntegral Xbar := originalGeometricOpen_isIntegral k K c U.ι
    let M := tameGenericMarking k K f
    let Ω := SeparableClosure (U : Scheme).functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntXbar
    let _ : Algebra Xbar.functionField Ω := M.fieldAlgebra
    let x := Xbar.genericExtensionMorphism Ω
    let x₀ := x ≫ pullback.snd b f
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q₀ := arithmeticFundamentalGroupHom l L g₀ y₀
    0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c U.ι) : ℤ) →
    ∀ σ : Set ℕ, (∃ ℓ ∈ σ, ℓ.Prime) →
    ∀ e : ArithmeticThreeStepQuotient p.ker ≃ₜ* ArithmeticThreeStepQuotient q₀.ker,
    ∃! φ : Gal(K/k) ≃ₜ* Gal(L/l),
      (∀ z, φ (arithmeticThreeStepProjection p z) = arithmeticThreeStepProjection q₀ (e z)) ∧
      let d' := changeField (base φ) d
      let g := V.ι ≫ d'
      let Ybar := (pullback b g : Scheme)
      let hIntYbar : IsIntegral Ybar := originalGeometricOpen_isIntegral k K d' V.ι
      let N := tameGenericMarking k K g
      let Λ := SeparableClosure (V : Scheme).functionField
      let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntYbar
      let _ : Algebra Ybar.functionField Λ := N.fieldAlgebra
      let y := Ybar.genericExtensionMorphism Λ
      let y' := y ≫ pullback.snd b g
      let q := arithmeticFundamentalGroupHom k K g y'
      ∃ t : fiber y₀ ≅ fiber y',
      ∃ a : ArithmeticThreeStepQuotient q₀.ker ≃ₜ* ArithmeticThreeStepQuotient q.ker,
        (∀ z, a (arithmeticThreeStepMk q₀.ker z) =
          arithmeticThreeStepMk q.ker (continuousConjAut t z)) ∧
        ∃ ha : ∀ z, arithmeticThreeStepProjection q (a (e z)) = arithmeticThreeStepProjection p z,
        let Ψ : OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
            (arithmeticThreeStepProjection q).toMonoidHom := OuterEquiv.mk ⟨e.trans a, ha⟩
        ∃! I : (U : Scheme) ≅ V, ∃ hI : I.hom ≫ g = f,
          let Ibar := coefficientBaseChangeSchemeIso b f g I hI
          ∃ s : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ z,
            geometricAbelianMap x y Ibar.hom s z =
              geometricAbelianActionOfThreeStepOuter k K f g x y σ Ψ z := by
  intro K L hUn hVn hUi hVi hNC hND hNU hNV f g₀ b Xbar hXi M Ω hIrrX algX x x₀ p q₀
    hHyper σ hσ e
  have : GeometricallyConnected f := GeometricallyIntegral.geometricallyConnected_of_open U.ι c
  have : GeometricallyConnected g₀ := GeometricallyIntegral.geometricallyConnected_of_open V.ι d
  obtain ⟨φ, ⟨he, hc⟩, -⟩ := threeStepComparison k K l L f g₀ x₀ y₀ e
  refine ⟨φ, ⟨he, ?_⟩, ?_⟩
  · intro d' g Ybar hYi N Λ hIrrY algY y y' q
    obtain ⟨t, a, ht, ha⟩ := hc g (changeField_comp (base φ) d V.ι) y'
    refine ⟨t, a, ht, ha, ?_⟩
    intro Ψ
    exact finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic
      k c d' U V hU hV hHyper σ hσ Ψ
  intro ψ hψ
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨w, rfl⟩ := arithmeticFundamentalGroupHom_surjective k K f x₀ z
  exact (hψ.1 (arithmeticThreeStepMk p.ker w)).trans (he (arithmeticThreeStepMk p.ker w)).symm

end AnabelianGeometry.Absolute
