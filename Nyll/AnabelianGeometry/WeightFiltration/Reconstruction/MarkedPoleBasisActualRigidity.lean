/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleAffineChartBasis
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCurveDerivationRigidity
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedAffineMarkPlaces
public import Nyll.SchemeTheory.Morphisms.MarkedAffineSectionEvaluation
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedAffineSectionResidue

/-! # Rigidity of the actual marked-pole basis and remaining marks -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus CategoryTheory
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

/-- The normalized basis of the actual marked ideal detects all bounded
first-order deformations preserving the remaining marked evaluations. -/
theorem derivation_eq_zero_of_actual_markedPoleBasis
    {K M B : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Fintype M]
    {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : M → (Spec (.of K) ⟶ X)) (hσ : ∀ m, σ m ≫ c = 𝟙 _)
    (hDistinct : Function.Injective (fun m => σ m (IsLocalRing.closedPoint K)))
    (omitted : M) (n : ℕ) (hn : 0 < n)
    (I : X.IdealSheafData) (hIeq : I = (σ omitted).ker ^ n) (hI : I.IsInvertible)
    [Nonempty I.supportComplement] (hAffine : IsAffineOpen I.supportComplement)
    (hInChart : ∀ m : {i // i ≠ omitted}, ⊤ ≤ (σ m.val) ⁻¹ᵁ I.supportComplement) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    let : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
    let U := I.supportComplement
    let : Algebra K Γ(X, U) := algebraOfHom c U
    2 * genusFF K X.functionField ≤ n →
    0 < (Fintype.card M : ℤ) + 2 * (genusFF K X.functionField : ℤ) - 2 →
    ∀ b : Module.Basis B K Γ(I.invModule, ⊤),
      let a := fun i => markedPoleSectionFunction I hI (b i)
      let p := fun m : {i // i ≠ omitted} =>
        affineMarkedSectionEvaluation c (σ m.val) (hσ m.val) U (hInChart m)
      ∀ δ : Derivation K Γ(X, U) Γ(X, U),
        (∀ i, δ (a i) ∈ Submodule.span K (Set.range a)) →
        (∀ m z, p m (δ z) = 0) → δ = 0 := by
  classical
  intro fieldAlgebra sectionsModule U chartAlgebra hLarge hStable b a p δ hBound hMarking
  obtain ⟨places, hCenters, hDegree⟩ :=
    exists_markedSections_placeEmbedding c σ hσ hDistinct
  let P := places omitted
  let E := Finset.univ.map places
  have hP : P ∈ E := Finset.mem_map.mpr ⟨omitted, Finset.mem_univ _, rfl⟩
  have hComp : (U : Set X) = {pointOfPlace c P}ᶜ := by
    change (I.supportComplement : Set X) = _
    rw [hIeq]
    exact markedPoleComplement_eq_placeComplement c (σ omitted) P
      (hCenters omitted) n hn.ne'
  have : IsScalarTower K Γ(X, U) (↑X.functionField : Type u) :=
    affineChart_functionField_scalarTower c U
  have hSpan :
      Submodule.map ((Algebra.linearMap Γ(X, U) (↑X.functionField : Type u)).restrictScalars K)
        (Submodule.span K (Set.range a)) = LSpace (Finsupp.single P (n : ℤ)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact markedPoleSectionBasis_span_LSpace c (σ omitted) P (hCenters omitted) n I hIeq hI b
  have hDegreeE : Divisor.degree (∑ v ∈ E, Finsupp.single v (1 : ℤ)) =
      (Fintype.card M : ℤ) := hDegree
  have hStableE : 0 < Divisor.degree (∑ v ∈ E, Finsupp.single v (1 : ℤ)) +
      2 * (genusFF K X.functionField : ℤ) - 2 := by
    rw [hDegreeE]
    exact hStable
  apply derivation_eq_zero_of_affine_markedCurve_boundedPoleBasis c U hAffine P E
    hP hComp n hn hLarge hStableE a hSpan δ hBound
  intro v hv hx z
  obtain ⟨m, _, hm⟩ := Finset.mem_map.mp hv
  have hvP : v ≠ P := by
    intro hvP
    change pointOfPlace c v ∈ (U : Set X) at hx
    rw [hComp] at hx
    exact hx (congrArg (pointOfPlace c) hvP)
  have hmOmitted : m ≠ omitted := fun he => hvP (hm.symm.trans (congrArg places he))
  let m' : {i // i ≠ omitted} := ⟨m, hmOmitted⟩
  let η := IsLocalRing.closedPoint K
  have hmCenter : σ m η = pointOfPlace c v :=
    (hCenters m).trans (congrArg (pointOfPlace c) hm)
  have hEval := residueBase_affineMarkedSectionEvaluation c (σ m) (hσ m) U
    (hInChart m') η (δ z)
  have hMarkZero :
      ((σ m).appLE U ⊤ (hInChart m') ≫ (Scheme.ΓSpecIso (.of K)).hom) (δ z) = 0 :=
    (affineMarkedSectionEvaluation_apply c (σ m) (hσ m) U (hInChart m') (δ z)).symm.trans
      (hMarking m' z)
  have hEvalZero : X.evaluation U (σ m η) (hInChart m' (by trivial)) (δ z) = 0 :=
    hEval.symm.trans ((congrArg (residueBase c (σ m η)) hMarkZero).trans (map_zero _))
  apply (X.evaluation_eq_zero_iff_notMem_basicOpen (pointOfPlace c v) hx (δ z)).mpr
  rw [← hmCenter]
  exact (X.evaluation_eq_zero_iff_notMem_basicOpen (σ m η)
    (hInChart m' (by trivial)) (δ z)).mp hEvalZero

end AnabelianGeometry.WeightFiltration
