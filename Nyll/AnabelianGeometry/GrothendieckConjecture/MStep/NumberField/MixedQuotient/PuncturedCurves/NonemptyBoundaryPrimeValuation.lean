/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenericFibreGenus
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.ActualPoleCharts
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.CommonSplitMarkedModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.CommonMarkedParameterModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ChosenDegreeOnePlaceModels


/-! # An odd prime-residue valuation using a nonempty split boundary -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve IsLocalRing
open CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- Choose a good residue characteristic away from the modulus for
a pair of hyperbolic curves with split marks. Only the source is required
to have a mark. The field used to split the marks stays fixed. -/
theorem exists_primeValuation_from_nonemptyBoundary
    (k K : Type) [Field k] [CharZero k] [Field.FG k] [Field K]
    [Algebra k K] [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
    (E : FiniteGaloisIntermediateField k K)
    {C D X Y : Scheme} [Nonempty X] [Nonempty Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i] :
    let b := Spec.algebraMap k K
    let M₁ := (Set.range (coefficientModelMap b c j ≫ (pullbackSymmetry b c).hom))ᶜ
    let M₂ := (Set.range (coefficientModelMap b d i ≫ (pullbackSymmetry b d).hom))ᶜ
    let a := Spec.algebraMap k E
    let cE := pullback.snd c a
    let dE := pullback.snd d a
    let jE := coefficientModelMap a c j ≫ (pullbackSymmetry a c).hom
    let iE := coefficientModelMap a d i ≫ (pullbackSymmetry a d).hom
    ∀ [Finite M₁] [Finite M₂] (m₁ : M₁ → (Spec (.of E) ⟶ pullback c a))
      (m₂ : M₂ → (Spec (.of E) ⟶ pullback d a))
      (_hm₁ : ∀ u, m₁ u ≫ cE = 𝟙 _) (_hm₂ : ∀ v, m₂ v ≫ dE = 𝟙 _),
    Function.Injective (fun u => m₁ u (closedPoint E)) →
    Function.Injective (fun v => m₂ v (closedPoint E)) →
    (Set.range jE)ᶜ = ⋃ u, Set.range (m₁ u) →
    (Set.range iE)ᶜ = ⋃ v, Set.range (m₂ v) →
    Nonempty M₁ →
    2 < 2 * SmoothProperCurve.geometricGenus k c + Nat.card M₁ →
    2 < 2 * SmoothProperCurve.geometricGenus k d + Nat.card M₂ →
    ∀ (ℓ N : ℕ) (_hN : 0 < N) (_hℓN : ℓ ∣ N),
      ∃ (F : FiniteGaloisIntermediateField k K) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ) (_hp : p.Prime) (v : Valuation L (WithZero (Multiplicative ℤ))),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ¬ p ∣ N ∧ ℓ ≠ p ∧
        let A := v.valuationSubring
        let s := Spec.map (CommRingCat.ofHom (residue A))
        ∃ (left : ChosenPlaceOpenCurve (F := L) (A := A) (j ≫ c) M₁)
          (right : ChosenPlaceOpenCurve (F := L) (A := A) (i ≫ d) M₂),
        MarkedResidueOpenIsomorphismsLift s left.base right.base
          left.boundary.supportComplement.ι right.boundary.supportComplement.ι := by
  intro b M₁ M₂ a cE dE jE iE hFinite₁ hFinite₂ m₁E m₂E hm₁E hm₂E hMarkInj₁ hMarkInj₂
    hMarkedE₁ hMarkedE₂ hSource hHyper₁ hHyper₂ ℓ N hN hℓN
  let f := j ≫ c
  let g := i ≫ d
  let : IsOpenImmersion jE := markedCoefficientOpen_isOpenImmersion a c j
  let : IsOpenImmersion iE := markedCoefficientOpen_isOpenImmersion a d i
  let : Nonempty (pullback a f : Scheme) := markedCoefficientOpen_nonempty (E := E) f
  let : Nonempty (pullback a g : Scheme) := markedCoefficientOpen_nonempty (E := E) g
  obtain ⟨R, hR, hFracR, hUnitR, model₁, model₂⟩ :=
    exists_common_coefficient_ring_of_split_sections k K c d E
      m₁E m₂E hm₁E hm₂E hMarkInj₁ hMarkInj₂ N hN.ne'
  let : IsFractionRing R E := hFracR
  obtain ⟨T₀, _, _, hT₀, _, hFracT₀, hUnitT₀, C₀, D₀, hPole₁, hPole₂⟩ :=
    exists_common_markedPoleModels R hR cE dE jE iE m₁E m₂E hm₁E hm₂E
      hMarkedE₁ hMarkedE₂ model₁ model₂ N hUnitR ∅
  let T := T₀.restrictScalars ℤ
  let : IsFractionRing T E := hFracT₀
  let : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  let : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton d
  let : IsIntegral (pullback c a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton cE
  let : IsIntegral (pullback d a : Scheme) := GeometricallyIntegral.isIntegral_of_subsingleton dE
  let : SmoothOfRelativeDimension 1 cE :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c a) inferInstance
  let : SmoothOfRelativeDimension 1 dE :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d a) inferInstance
  have hHyperC : 2 < 2 * SmoothProperCurve.geometricGenus E cE + Nat.card M₁ := by
    rw [geometricGenus_pullback_snd_field k E c]
    exact hHyper₁
  have hHyperD : 2 < 2 * SmoothProperCurve.geometricGenus E dE + Nat.card M₂ := by
    rw [geometricGenus_pullback_snd_field k E d]
    exact hHyper₂
  obtain ⟨S, hTS, hS, ⟨family⟩⟩ :=
    exists_common_marked_parameter_models_of_hyperbolic E K T hT₀ C₀ D₀
      hSource hHyperC hHyperD hPole₁ hPole₂
  exact exists_primeValuation_from_parameterFamily k K E T S hTS hS c d j i
    m₁E m₂E hm₁E hm₂E hMarkedE₁ hMarkedE₂ C₀ D₀ family ℓ N hN hℓN

end AnabelianGeometry.WeightFiltration
