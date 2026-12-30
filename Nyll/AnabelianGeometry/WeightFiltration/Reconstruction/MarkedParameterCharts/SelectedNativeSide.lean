/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedPoleBases
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeMarkedParameterPair
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeDVRParameterChart

/-! # The native parameter chart from the selected pole bases -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open EtaleFundamentalGroups

open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The selected low and higher bases give one side of the exact native
parameter presentation at any valuation with those coefficient maps. -/
theorem hasNativeMarkedDVRParameterSide_of_selectedPoleBases
    {T S R P A Q E I J M : Type} [CommRing T] [CommRing S] [CommRing R] [CommRing P]
    [CommRing A] [Field Q] [Field E] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    [Algebra T A] [Algebra S A] [Algebra R A] [IsScalarTower T S A] [IsScalarTower T R A]
    [IsScalarTower S R A] [Algebra T Q] [Algebra S Q] [Algebra R Q] [Algebra A Q]
    [IsScalarTower T S Q] [IsScalarTower T R Q] [IsScalarTower S R Q]
    [IsScalarTower T A Q] [IsScalarTower R A Q] [Algebra S E]
    [Algebra T P] [Algebra P A] [Algebra P Q] [Algebra R P]
    [IsScalarTower T P A] [IsScalarTower R P A] [IsScalarTower R P Q] [IsScalarTower P A Q]
    (e : IsLocalRing.ResidueField A ≃+* Q)
    (he : algebraMap A Q = e.toRingHom.comp (IsLocalRing.residue A))
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (m : M → (Spec (.of T) ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun i => m i z))
    (pole : M) (n k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0)
    (hAffine : IsAffineOpen (m pole).ker.supportComplement)
    (low : NormalizedLowChart (S := S) c (m pole) (hm pole) n) :
    let bS := specMap T S
    let bR := specMap T R
    let sS := markedSectionAfterBaseChange (S := S) c (m pole) (hm pole)
    let cS := pullback.snd c bS
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let US := (markedPoleIdeal (S := S) c (m pole) (hm pole) n).supportComplement
    let UR := (markedPoleIdeal (S := R) c (m pole) (hm pole) n).supportComplement
    let UQ := (markedPoleIdeal (S := Q) c (m pole) (hm pole) n).supportComplement
    ∀ (eqs : I → MvPolynomial J Γ(pullback c bS, US))
      (high : HigherPoleBasis (K := E) (R := R) cS sS hsS US eqs k),
      Nonempty UQ →
    let B := Γ(pullback c bR, UR)
    let _ : Algebra R B := algebraOfHom (pullback.snd c bR) UR
    let inc : B →ₐ[R] P ⊗[R] B := markedDeltaCoefficientInclusion
    let a := selectedLowFunctions (R := R) c (m pole) (hm pole) n low
    let u := selectedHigherFunctions (R := R) c (m pole) (hm pole) n low
      k high.rank hn hk high.invertible high.basis
    let rel := markedDeltaCoefficientRelations (S := R) low.relations
    let p := normalizedMarkedChartEvaluation (R := R) c m hm pole n hn hDistinct
    let bP := specMap T P
    let aP := specMap P A
    let cP := pullback.snd c bP
    let cA := pullback.snd cP aP
    let mP i := baseChangeBoundarySection c bP (m i) (hm i)
    let hmP i : mP i ≫ cP = 𝟙 _ := baseChangeBoundarySection_snd c bP (m i) (hm i)
    let mA i := baseChangeBoundarySection cP aP (mP i) (hmP i)
    let hmA i : mA i ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cP aP (mP i) (hmP i)
    ∀ (coeff : Fin high.rank → P ⊗[R] B), (∀ j, coeff j = inc (u j)) →
      HasNativeMarkedDVRParameterSide cA (specMap A Q) rfl mA hmA pole n
        (inc ∘ a) (markedDeltaCoefficientRelations (S := P) rel)
        (markedDeltaCoefficientMark ∘ p) coeff := by
  intro bS bR sS cS hsS US UR UQ eqs high hNe B algB inc a u rel p bP aP cP cA mP hmP mA hmA
    coeff hCoeff
  let g := selectedLowProjection (R := R) c (m pole) (hm pole) n low
  obtain ⟨hCart, hProj, hOpen, _⟩ :=
    selectedLowProjection_spec (R := R) c (m pole) (hm pole) n low
  have hOpenHigh := selectedHigherProjection_open (R := R)
    c (m pole) (hm pole) n low k hn hk
  obtain ⟨η, hCartQ, hProjQ, hOpenQ, hInvertQ, basisQ, hBasisQ⟩ := high.normalized.1 Q
  obtain ⟨hVA, hVQ, hRes, Rank, hInv, basis, G, hSurj, hRel, hEval, hEvalQ, hLI, hLIQ, hSpan⟩ :=
    exists_nativeMarkedDVRParameterChart (S := S) (R := R) (P := P)
      e he c m hm hDistinct pole n k high.rank hn hk hAffine low
      g hCart hProj hOpen hOpenHigh high.invertible high.basis
      η hProjQ hCartQ.w hOpenQ.le hInvertQ basisQ hBasisQ hNe coeff hCoeff
  exact ⟨hRes, hVA, hVQ, Rank, hInv, basis, G, hSurj, hRel, hEval, hEvalQ, hLI, hLIQ, hSpan⟩

end AnabelianGeometry.WeightFiltration
