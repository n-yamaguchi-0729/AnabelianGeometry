/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.Absolute.MetabelianComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.MetabelianCurveReconstruction
public import Nyll.SchemeTheory.FunctionFields.GeometricallyConnectedOpen

/-! # Absolute metabelian reconstruction of hyperbolic curves -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.Absolute

/-- The unmarked metabelian isomorphism determines a unique arithmetic
comparison. After changing the target structure map by its field map,
the resulting geometric abelian action determines a unique curve
isomorphism. Only the source is required to be hyperbolic of type
different from (1,1). -/
theorem metabelianCurveReconstruction
    (k K l L : Type) [Field k] [Field K] [Field l] [Field L]
    [CharZero k] [CharZero l] [Field.FG k] [Field.FG l]
    [Algebra k K] [Algebra l L] [IsSepClosure k K] [IsSepClosure l L]
    [IsAlgClosed K] [IsAlgClosed L] [CharZero K]
    {C D X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of l)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (y₀ : Spec (.of Ω) ⟶ Y) :
    let f := j ≫ c
    let g₀ := i ≫ d
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let _ : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    let _ : GeometricallyIntegral c :=
      Smooth.geometricallyIntegral_of_geometricallyConnected c
    let hIntU : IsIntegral U := originalGeometricOpen_isIntegral k K c j
    let Ω₁ := SeparableClosure X.functionField
    let m₁ := tameGenericMarking k K f
    let _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U hIntU
    let _ : Algebra U.functionField Ω₁ := m₁.fieldAlgebra
    let x := U.genericExtensionMorphism Ω₁
    let x₀ := x ≫ pullback.snd b f
    let p := arithmeticFundamentalGroupHom k K f x₀
    let q₀ := arithmeticFundamentalGroupHom l L g₀ y₀
    let r := Nat.card ((Set.range (coefficientModelMap b c j))ᶜ :
      Set ↥(pullback b c : Scheme))
    (2 < 2 * SmoothProperCurve.geometricGenus k c + r) →
    (SmoothProperCurve.geometricGenus k c, r) ≠ (1, 1) →
    ∀ e : ArithmeticMetabelianQuotient p.ker ≃ₜ* ArithmeticMetabelianQuotient q₀.ker,
    ∃! φ : Gal(K/k) ≃ₜ* Gal(L/l),
      (∀ z, φ (arithmeticMetabelianProjection p z) = arithmeticMetabelianProjection q₀ (e z)) ∧
      let d' := changeField (base φ) d
      let g := i ≫ d'
      let V := (pullback b g : Scheme)
      let _ : Smooth d' := SmoothOfRelativeDimension.smooth 1 d'
      let _ : GeometricallyIntegral d' :=
        Smooth.geometricallyIntegral_of_geometricallyConnected d'
      let hIntV : IsIntegral V := originalGeometricOpen_isIntegral k K d' i
      let Ω₂ := SeparableClosure Y.functionField
      let m₂ := tameGenericMarking k K g
      let _ : IrreducibleSpace V := @irreducibleSpace_of_isIntegral V hIntV
      let _ : Algebra V.functionField Ω₂ := m₂.fieldAlgebra
      let y := V.genericExtensionMorphism Ω₂
      let y' := y ≫ pullback.snd b g
      let q := arithmeticFundamentalGroupHom k K g y'
      ∃ t : fiber y₀ ≅ fiber y',
      ∃ a : ArithmeticMetabelianQuotient q₀.ker ≃ₜ* ArithmeticMetabelianQuotient q.ker,
        (∀ z, a (arithmeticMetabelianMk q₀.ker z) =
          arithmeticMetabelianMk q.ker (continuousConjAut t z)) ∧
        ∃ ha : ∀ z, arithmeticMetabelianProjection q (a (e z)) = arithmeticMetabelianProjection p z,
        ∃! I : X ≅ Y, ∃ hI : I.hom ≫ g = f,
          let Ibar := coefficientBaseChangeSchemeIso b f g I hI
          ∃ s : fiber (x ≫ Ibar.hom) ≅ fiber y, ∀ z,
            geometricAbelianMap x y Ibar.hom s z =
              geometricAbelianEquivOfMixed k K f g x y Set.univ
                (mixedEquivOfMetabelian Set.univ p q (e.trans a) ha)
                (mixedEquivOfMetabelian_over_base Set.univ p q (e.trans a) ha) z := by
  intro f g₀ b U hSmoothC hC hU Ω₁ m₁ hIrrU hΩ₁ x x₀ p q₀ r hHyper hExc e
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : GeometricallyIntegral d := Smooth.geometricallyIntegral_of_geometricallyConnected d
  have : GeometricallyConnected f := GeometricallyIntegral.geometricallyConnected_of_open j c
  have : GeometricallyConnected g₀ := GeometricallyIntegral.geometricallyConnected_of_open i d
  obtain ⟨φ, ⟨he, hc⟩, -⟩ := metabelianComparison k K l L f g₀ x₀ y₀ e
  refine ⟨φ, ⟨he, ?_⟩, ?_⟩
  · intro d' g V hSmoothD hD hV Ω₂ m₂ hIrrV hΩ₂ y y' q
    obtain ⟨t, a, ht, ha⟩ := hc g (changeField_comp (base φ) d i) y'
    refine ⟨t, a, ht, ha, ?_⟩
    exact finitelyGeneratedMetabelianCurveReconstruction_of_isSepClosure
      k K c d' j i hHyper hExc (e.trans a) ha
  intro ψ hψ
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨w, rfl⟩ := arithmeticFundamentalGroupHom_surjective k K f x₀ z
  exact (hψ.1 (arithmeticMetabelianMk p.ker w)).trans (he (arithmeticMetabelianMk p.ker w)).symm

end AnabelianGeometry.Absolute
