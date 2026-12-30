/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.IntegralMarkedPolePresentations
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.BoundedMarkedEquationCoeffPole
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleAffineChartBasis

/-! # Normalized pole bounds for the actual marked equations -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve AlgebraicCurve.Modulus CategoryTheory CategoryTheory.Limits
open MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

private theorem coefficient_germ_eq_of_chart_eq
    {X C : Scheme} [IsIntegral C] (π : C ⟶ X) (U : X.Opens)
    {V W : C.Opens} [Nonempty V] [Nonempty W] (h : V = W)
    (hv : V ≤ π ⁻¹ᵁ U) (hw : W ≤ π ⁻¹ᵁ U) (z : Γ(X, U)) :
    algebraMap Γ(C, V) C.functionField (π.appLE U V hv z) =
      algebraMap Γ(C, W) C.functionField (π.appLE U W hw z) := by
  subst W
  rfl

private theorem positivePoleComplement_eq
    {X : Scheme} (I : X.IdealSheafData) (n : ℕ) (hn : n ≠ 0) :
    (I ^ n).supportComplement = I.supportComplement := by
  change (I ^ n).support.compl = I.support.compl
  rw [Scheme.IdealSheafData.support_pow _ n hn]

/-- The actual equation coefficients have a positive pole bound on the
literal generic affine complement. Every normalized section basis at this
bound is linearly independent and spans these same coefficients. -/
theorem exists_marked_equations_normalizedPoleBound
    {R K E V : Type} [CommRing R] [Field K] [Algebra R K] [Finite E]
    {X : Scheme} (c : X ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    [Nonempty (markedSectionAfterBaseChange (S := K) c σ hσ).ker.supportComplement]
    (equations : E → MvPolynomial V Γ(X, σ.ker.supportComplement)) :
    let bK := specMap R K
    let XK := pullback c bK
    let cK := pullback.snd c bK
    let πK := pullback.fst c bK
    let σK := markedSectionAfterBaseChange (S := K) c σ hσ
    ∃ n : ℕ, n ≠ 0 ∧
      let IK := σK.ker ^ n
      let UK := IK.supportComplement
      ∃ hOpen : UK = πK ⁻¹ᵁ σ.ker.supportComplement,
        let _ : Algebra K Γ(XK, UK) := algebraOfHom cK UK
        let _ : Module K Γ(IK.invModule, ⊤) := moduleSectionsOfHom cK IK.invModule ⊤
        ∀ (hI : IK.IsInvertible) {J : Type} (basis : Module.Basis J K Γ(IK.invModule, ⊤)),
          let family i := markedPoleSectionFunction IK hI (basis i)
          LinearIndependent K family ∧
            ∀ e d, πK.appLE σ.ker.supportComplement UK hOpen.le ((equations e).coeff d) ∈
              Submodule.span K (Set.range family) := by
  intro bK XK cK πK σK
  let U := σ.ker.supportComplement
  let U₁ := σK.ker.supportComplement
  let : IsIntegral XK := SmoothProperCurve.isIntegral_pullback_Spec_field bK
  let : IsProper cK := inferInstanceAs (IsProper (pullback.snd c bK))
  let : SmoothOfRelativeDimension 1 cK :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bK))
  let : GeometricallyIntegral cK := inferInstanceAs (GeometricallyIntegral (pullback.snd c bK))
  let : Algebra K XK.functionField := (baseToFunctionField cK).toAlgebra
  have hσK : σK ≫ cK = 𝟙 _ := pullback.lift_snd _ _ _
  have hOpen₁ : U₁ = πK ⁻¹ᵁ U := by
    simpa only [pow_one] using (markedPoleComplement_preimage (S := K) c σ hσ 1).symm
  have hAff₁ : IsAffineOpen U₁ := by
    simpa only [pow_one] using isAffineOpen_markedPoleComplement cK σK hσK 1 one_ne_zero
  obtain ⟨P, hP⟩ := exists_markedPolePlace_of_fieldSection cK σK hσK
  have hPlace₁ : (U₁ : Set XK) = {pointOfPlace cK P}ᶜ := by
    simpa only [pow_one] using markedPoleComplement_eq_placeComplement cK σK P hP 1 one_ne_zero
  let eq₁ (e : E) := MvPolynomial.map (πK.appLE U U₁ hOpen₁.le).hom (equations e)
  obtain ⟨n, hn, hBound⟩ := exists_singlePoleBound_of_equationCoefficients
    cK U₁ hAff₁ eq₁ 1 P hPlace₁
  have hn₀ : n ≠ 0 := (Nat.succ_le_iff.mp hn).ne'
  refine ⟨n, hn₀, ?_⟩
  intro IK UK
  have hChart : UK = U₁ := positivePoleComplement_eq σK.ker n hn₀
  have hOpen : UK = πK ⁻¹ᵁ U := hChart.trans hOpen₁
  let : Nonempty UK := hChart.symm ▸ (inferInstance : Nonempty U₁)
  refine ⟨hOpen, ?_⟩
  intro alg modK hI J basis family
  let : IsScalarTower K Γ(XK, UK) XK.functionField :=
    affineChart_functionField_scalarTower cK UK
  obtain ⟨Q, hQ, _, hLI, hSpan⟩ :=
    markedPoleSectionBasis_affineChart cK σK hσK n hn₀ IK rfl hI basis
  have heq : Q = P := pointOfPlace_injective cK (hQ.symm.trans hP)
  rw [heq] at hSpan
  refine ⟨hLI, fun e d => ?_⟩
  let value := πK.appLE U UK hOpen.le ((equations e).coeff d)
  have hmem : algebraMap Γ(XK, UK) XK.functionField value ∈ LSpace (Finsupp.single P (n : ℤ)) := by
    have h₁ := hBound e d
    rw [show (eq₁ e).coeff d = πK.appLE U U₁ hOpen₁.le ((equations e).coeff d) from
      MvPolynomial.coeff_map _ _ _] at h₁
    change algebraMap Γ(XK, UK) XK.functionField
      (πK.appLE U UK hOpen.le ((equations e).coeff d)) ∈ _
    rw [coefficient_germ_eq_of_chart_eq πK U hChart hOpen.le hOpen₁.le]
    exact h₁
  rw [← hSpan] at hmem
  obtain ⟨z, hz, hEq⟩ := Submodule.mem_map.mp hmem
  have hz' : z = value := XK.germToFunctionField_injective UK hEq
  change value ∈ Submodule.span K (Set.range family)
  exact hz' ▸ hz

end AnabelianGeometry.WeightFiltration
