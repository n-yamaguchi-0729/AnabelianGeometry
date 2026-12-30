/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeMarkedParameterPair
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeDVRChartComparison

/-! # Paired marked lifts after the two original scalar maps -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open EtaleFundamentalGroups IsLocalRing
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Apply the paired lifting theorem after the original two scalar maps.
The markings presented to the theorem are the actual base changes. -/
theorem exists_nativeMarkedOpenIso_of_baseChangedParameterSides
    {T S A Q B C I J K L M N : Type}
    [CommRing T] [CommRing S] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Field Q]
    [CommRing B] [CommRing C] [Algebra S B] [Algebra S C]
    [Algebra T S] [Algebra S A] [Algebra A Q] [Algebra S Q] [IsScalarTower S A Q]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y : Scheme} (c : X ⟶ Spec (.of T)) (d : Y ⟶ Spec (.of T))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : M → (Spec (.of T) ⟶ X)) (n : N → (Spec (.of T) ⟶ Y))
    (hm : ∀ t, m t ≫ c = 𝟙 _) (hn : ∀ t, n t ≫ d = 𝟙 _)
    (hiM : ∀ z : Spec (.of T), Function.Injective (fun t => m t z))
    (hiN : ∀ z : Spec (.of T), Function.Injective (fun t => n t z))
    (τ : M ≃ N) (pole : M) (degree : ℕ) (hDegree : degree ≠ 0)
    (a : I → B) (b : J → C) (ra : Finset (MvPolynomial I S)) (rb : Finset (MvPolynomial J S))
    (p : {t : M // t ≠ pole} → B →ₐ[S] S) (q : {t : N // t ≠ τ pole} → C →ₐ[S] S)
    (bCoeff : MarkedIsomEquationCoefficients (R := S) (C₀ := K)
      (markedIsomFirstAlgebraEquation a rb))
    (cCoeff : MarkedIsomEquationCoefficients (R := S) (C₀ := L)
      (markedIsomSecondAlgebraEquation b ra)) :
    let s := specMap A Q
    let bS := specMap T S
    let bA := specMap S A
    let cS := pullback.snd c bS
    let dS := pullback.snd d bS
    let cA := pullback.snd cS bA
    let dA := pullback.snd dS bA
    let mS t := baseChangeBoundarySection c bS (m t) (hm t)
    let nS t := baseChangeBoundarySection d bS (n t) (hn t)
    let hmS t : mS t ≫ cS = 𝟙 _ := baseChangeBoundarySection_snd c bS (m t) (hm t)
    let hnS t : nS t ≫ dS = 𝟙 _ := baseChangeBoundarySection_snd d bS (n t) (hn t)
    let mA t := baseChangeBoundarySection cS bA (mS t) (hmS t)
    let nA t := baseChangeBoundarySection dS bA (nS t) (hnS t)
    let hmA t : mA t ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cS bA (mS t) (hmS t)
    let hnA t : nA t ≫ dA = 𝟙 _ := baseChangeBoundarySection_snd dS bA (nS t) (hnS t)
    ∀ {U V : Scheme} (i : U ⟶ pullback cS bA) (j : V ⟶ pullback dS bA)
      [IsOpenImmersion i] [IsOpenImmersion j],
    (Set.range i)ᶜ = ⋃ t, Set.range (mA t) →
    (Set.range j)ᶜ = ⋃ t, Set.range (nA t) →
    ∀ (W : pullback s cA ≅ pullback s dA)
      (H : pullback s (i ≫ cA) ≅ pullback s (j ≫ dA)),
    W.hom ≫ pullback.fst s dA = pullback.fst s cA →
    H.hom ≫ coefficientModelMap s dA j = coefficientModelMap s cA i ≫ W.hom →
    (∀ t, chosenPlaceResidueSection s cA (mA t) (hmA t) ≫ W.hom =
      chosenPlaceResidueSection s dA (nA (τ t)) (hnA (τ t))) →
    HasNativeMarkedDVRParameterSide cA s rfl mA hmA pole degree a ra p bCoeff.elements →
    HasNativeMarkedDVRParameterSide dA s rfl nA hnA (τ pole) degree b rb q cCoeff.elements →
    let ν := markEquivWithoutPole τ pole
    let D := BoundedMarkedIsomParameterRing a b ra rb p (q ∘ ν) bCoeff cCoeff
    (∀ u : D →+* Q,
      u.comp (algebraMap S D) = (algebraMap A Q).comp (algebraMap S A) →
      ∃ z : D →+* A, z.comp (algebraMap S D) = algebraMap S A ∧
        (algebraMap A Q).comp z = u) →
    ∃ (J : U ≅ V) (_hJ : J.hom ≫ (j ≫ dA) = i ≫ cA),
      H.hom ≫ pullback.snd s (j ≫ dA) = pullback.snd s (i ≫ cA) ≫ J.hom := by
  intro s bS bA cS dS cA dA mS nS hmS hnS mA nA hmA hnA U V i j hi hj
    hM hN W H hW hH hMatch left right ν D hLift
  let : IsProper cS := inferInstanceAs (IsProper (pullback.snd c bS))
  let : IsProper dS := inferInstanceAs (IsProper (pullback.snd d bS))
  let : SmoothOfRelativeDimension 1 cS :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bS))
  let : SmoothOfRelativeDimension 1 dS :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd d bS))
  let : GeometricallyIntegral cS := inferInstanceAs (GeometricallyIntegral (pullback.snd c bS))
  let : GeometricallyIntegral dS := inferInstanceAs (GeometricallyIntegral (pullback.snd d bS))
  let : IsProper cA := inferInstanceAs (IsProper (pullback.snd cS bA))
  let : IsProper dA := inferInstanceAs (IsProper (pullback.snd dS bA))
  let : SmoothOfRelativeDimension 1 cA :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd cS bA))
  let : SmoothOfRelativeDimension 1 dA :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd dS bA))
  let : GeometricallyIntegral cA := inferInstanceAs (GeometricallyIntegral (pullback.snd cS bA))
  let : GeometricallyIntegral dA := inferInstanceAs (GeometricallyIntegral (pullback.snd dS bA))
  have hMP := baseChangeBoundarySection_pointwise_injective c bS m hm hiM
  have hNP := baseChangeBoundarySection_pointwise_injective d bS n hn hiN
  have hMA := baseChangeBoundarySection_pointwise_injective cS bA mS hmS hMP
  have hNA := baseChangeBoundarySection_pointwise_injective dS bA nS hnS hNP
  exact exists_nativeMarkedOpenIso_of_pairedDVRParameterSides
    cA dA i j s rfl mA nA hmA hnA hMA hNA hM hN τ pole degree hDegree
    W H hW hH hMatch a b ra rb p q bCoeff cCoeff left right hLift

end AnabelianGeometry.WeightFiltration
