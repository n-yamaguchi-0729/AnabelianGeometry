/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteBoundedMarkedAlgebraIsomorphisms
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterGeometricTangent
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCurveDerivationRigidity
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedAffineParameterCoefficients
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.BoundedMarkedEquationCoeffPole
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedSinglePoleFiniteFamily
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # Finiteness of marked bounded single-pole algebra isomorphisms -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover
open AlgebraicCurve AlgebraicCurve.Modulus
open AlgebraicCurves.RelativeDivisors CategoryTheory
open MvPolynomial

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The finite equations on the affine chart admit scalar coefficient
expansions in a basis of an actual bounded-pole space. -/
theorem exists_singlePoleEquationCoefficients
    {K E V : Type u} [Field K] [PerfectField K] [Finite E]
    {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of K))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (U : C.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (equations : E → MvPolynomial V Γ(C, U)) (minimum : ℕ) :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    let _ : Algebra K Γ(C, U) := algebraOfHom c U
    let _ : IsScalarTower K Γ(C, U) C.functionField := affineChart_functionField_scalarTower c U
    ∀ P : Place K C.functionField, (U : Set C) = {pointOfPlace c P}ᶜ →
    ∃ n : ℕ, minimum ≤ n ∧ ∃ (m : ℕ)
      (coeffs : MarkedIsomEquationCoefficients (R := K) (C₀ := ULift.{u} (Fin m)) equations),
        LinearIndependent K coeffs.elements ∧
        Submodule.map
          ((Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K)
          (Submodule.span K (Set.range coeffs.elements)) = LSpace (Finsupp.single P (n : ℤ)) := by
  intro hField hChart hTower P hP
  obtain ⟨n, hn, hBound⟩ :=
    exists_singlePoleBound_of_equationCoefficients c U hU equations minimum P hP
  obtain ⟨m, b, hb, hSpan⟩ := exists_singlePoleBasis_affine_complement c U hU P hP n
  let basis : ULift.{u} (Fin m) → Γ(C, U) := b ∘ ULift.down
  have hrange : Set.range basis = Set.range b := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.down, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ULift.up i, rfl⟩
  have hCoeff (e : E) (d : V →₀ ℕ) :
      (equations e).coeff d ∈ Submodule.span K (Set.range basis) := by
    rw [hrange]
    have hmem := hBound e d
    rw [← hSpan] at hmem
    obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hmem
    have hz' : z = (equations e).coeff d := C.germToFunctionField_injective U he
    exact hz' ▸ hz
  obtain ⟨coeffs, hCoeffBasis⟩ := exists_markedIsomEquationCoefficients_of_coeff_mem_span
    equations basis hCoeff
  refine ⟨n, hn, m, coeffs, ?_, ?_⟩
  · rw [hCoeffBasis]
    exact hb.comp ULift.down ULift.down_injective
  · rw [hCoeffBasis, hrange]
    exact hSpan

/-- On the two fixed geometric marked charts, bounded derivation rigidity
makes the collection of marked affine isomorphisms finite. The scalar
coefficients of their actual equations are constructed from the charts. -/
theorem finite_markedSinglePoleAlgebraIsomorphisms
    {K I J M : Type u} [Field K] [IsAlgClosed K] [Finite I] [Finite J]
    {C D : Scheme.{u}} [IsIntegral C] [IsIntegral D]
    (c : C ⟶ Spec (.of K)) (d : D ⟶ Spec (.of K)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    (U : C.Opens) (V : D.Opens) [Nonempty U] [Nonempty V]
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
    let _ : Algebra K D.functionField := (baseToFunctionField d).toAlgebra
    let _ : Algebra K Γ(C, U) := algebraOfHom c U
    let _ : Algebra K Γ(D, V) := algebraOfHom d V
    ∀ (P : Place K C.functionField) (Q : Place K D.functionField),
      (U : Set C) = {pointOfPlace c P}ᶜ → (V : Set D) = {pointOfPlace d Q}ᶜ →
      ∀ (a : I → Γ(C, U)) (b : J → Γ(D, V))
        (ra : Finset (MvPolynomial I K)) (rb : Finset (MvPolynomial J K))
        (p : M → Γ(C, U) →ₐ[K] K) (q : M → Γ(D, V) →ₐ[K] K),
        Function.Surjective (aeval a : MvPolynomial I K →ₐ[K] Γ(C, U)) →
        Function.Surjective (aeval b : MvPolynomial J K →ₐ[K] Γ(D, V)) →
        RingHom.ker (aeval a : MvPolynomial I K →ₐ[K] Γ(C, U)).toRingHom =
          Ideal.span (↑ra : Set (MvPolynomial I K)) →
        RingHom.ker (aeval b : MvPolynomial J K →ₐ[K] Γ(D, V)).toRingHom =
          Ideal.span (↑rb : Set (MvPolynomial J K)) →
        LinearIndependent K a → LinearIndependent K b →
        (∀ δ : Derivation K Γ(C, U) Γ(C, U),
          (∀ i, δ (a i) ∈ Submodule.span K (Set.range a)) →
            (∀ m z, p m (δ z) = 0) → δ = 0) →
        (∀ δ : Derivation K Γ(D, V) Γ(D, V),
          (∀ j, δ (b j) ∈ Submodule.span K (Set.range b)) →
            (∀ m z, q m (δ z) = 0) → δ = 0) →
        Finite {E : Γ(C, U) ≃ₐ[K] Γ(D, V) //
          (∀ m, (q m).comp E.toAlgHom = p m) ∧
          (∀ i, E (a i) ∈ Submodule.span K (Set.range b)) ∧
          ∀ j, E.symm (b j) ∈ Submodule.span K (Set.range a)} := by
  intro hFC hFD hAC hAD P Q hP hQ a b ra rb p q ha hb hka hkb hliA hliB hDerA hDerB
  let : Fintype I := Fintype.ofFinite I
  let : Fintype J := Fintype.ofFinite J
  let A := Γ(C, U)
  let B := Γ(D, V)
  let gA := AlgHom.id K A
  let gB := AlgHom.id K B
  obtain ⟨_, _, _, coeffA, hCoeffA, _⟩ := exists_singlePoleEquationCoefficients
    c U hU (markedIsomFirstAlgebraEquation a rb) 0 P hP
  obtain ⟨_, _, _, coeffB, hCoeffB, _⟩ := exists_singlePoleEquationCoefficients
    d V hV (markedIsomSecondAlgebraEquation b ra) 0 Q hQ
  have hmap (Z : Type u) :
      (MvPolynomial.map (algebraMap K K) : MvPolynomial Z K →+* MvPolynomial Z K) =
        RingHom.id (MvPolynomial Z K) := by
    rw [Algebra.algebraMap_self]
    apply RingHom.ext
    exact MvPolynomial.map_id
  have hka' : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I K →ₐ[K] A).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap K K) '' (↑ra : Set (MvPolynomial I K))) := by
    simpa only [hmap I, RingHom.coe_id, Set.image_id, gA, AlgHom.coe_id, Function.id_comp] using hka
  have hkb' : RingHom.ker (aeval (gB ∘ b) : MvPolynomial J K →ₐ[K] B).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap K K) '' (↑rb : Set (MvPolynomial J K))) := by
    simpa only [hmap J, RingHom.coe_id, Set.image_id, gB, AlgHom.coe_id, Function.id_comp] using hkb
  have hRa (r : MvPolynomial I K) (hr : r ∈ ra) :
      aeval (gA ∘ a) (MvPolynomial.map (algebraMap K K) r) = 0 := by
    apply RingHom.mem_ker.mp
    change MvPolynomial.map (algebraMap K K) r ∈
      RingHom.ker (aeval (gA ∘ a) : MvPolynomial I K →ₐ[K] A).toRingHom
    rw [hka']
    exact Ideal.subset_span ⟨r, hr, rfl⟩
  have hRb (r : MvPolynomial J K) (hr : r ∈ rb) :
      aeval (gB ∘ b) (MvPolynomial.map (algebraMap K K) r) = 0 := by
    apply RingHom.mem_ker.mp
    change MvPolynomial.map (algebraMap K K) r ∈
      RingHom.ker (aeval (gB ∘ b) : MvPolynomial J K →ₐ[K] B).toRingHom
    rw [hkb']
    exact Ideal.subset_span ⟨r, hr, rfl⟩
  let equations := markedIsomCoefficientEquation a b ra rb p q coeffA coeffB
  have hT := boundedMarkedParameter_geometricSolution_eq_constant
    a b ra rb p q coeffA coeffB gA gB ha hb hka' hkb' p q (fun _ _ => rfl) (fun _ _ => rfl)
    hliA hliB hCoeffA hCoeffB hDerA hDerB
  obtain ⟨hFinite, _⟩ := markedParameter_finite_etale_of_geometric_dualNumber_solution_constant
    (K := K) (L := K) equations hT
  exact finite_markedAlgEquiv_of_finite_parameterAlgebra a b ra rb p q coeffA coeffB
    gA gB hRa hRb p q (fun _ _ => rfl) (fun _ _ => rfl) hCoeffA hCoeffB ha hFinite

end AnabelianGeometry.WeightFiltration
