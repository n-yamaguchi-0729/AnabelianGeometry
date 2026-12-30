/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCurveDerivationRigidity
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.MarkedPoleAffineChartBasis

/-! # Affine presentations from complete marked pole bases -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover
open AlgebraicCurve AlgebraicCurve.Modulus AlgebraicCurves.RelativeDivisors CategoryTheory
open MvPolynomial

namespace AnabelianGeometry.WeightFiltration

universe u

/-- For all sufficiently large exponents the actual normalized basis
presents the affine chart complementary to the distinguished section. -/
theorem exists_markedPoleBasis_affinePresentation
    {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (σ : Spec (.of K) ⟶ C) (hσ : σ ≫ c = 𝟙 _)
    [Nonempty σ.ker.supportComplement] (hAffine : IsAffineOpen σ.ker.supportComplement) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≠ 0 →
      let I := σ.ker ^ n
      let U := I.supportComplement
      let _ : Algebra K Γ(C, U) := algebraOfHom c U
      let _ : Module K Γ(I.invModule, ⊤) := moduleSectionsOfHom c I.invModule ⊤
      ∀ (B : Type u) [Fintype B] (hI : I.IsInvertible) (b : Module.Basis B K Γ(I.invModule, ⊤)),
      let a := fun v : B => markedPoleSectionFunction I hI (b v)
      let f : MvPolynomial B K →ₐ[K] Γ(C, U) := aeval a
      ∃ r : Finset (MvPolynomial B K), Function.Surjective f ∧
        RingHom.ker f.toRingHom = Ideal.span (↑r : Set (MvPolynomial B K)) := by
  let _ : Algebra K C.functionField := (baseToFunctionField c).toAlgebra
  obtain ⟨P, hP⟩ := exists_markedPolePlace_of_fieldSection c σ hσ
  let U₀ := σ.ker.supportComplement
  have hU₀ : (U₀ : Set C) = {pointOfPlace c P}ᶜ := by
    simpa only [U₀, pow_one] using markedPoleComplement_eq_placeComplement c σ P hP 1 one_ne_zero
  obtain ⟨N, hN⟩ := exists_boundedPolePresentation_affine_complement c U₀ hAffine P hU₀
  have hTransfer (U : C.Opens) [Nonempty U] (hU : (U : Set C) = {pointOfPlace c P}ᶜ) :
      let _ : Algebra K Γ(C, U) := algebraOfHom c U
      let _ : IsScalarTower K Γ(C, U) C.functionField := affineChart_functionField_scalarTower c U
      ∀ n : ℕ, N ≤ n → ∀ (B : Type u) [Fintype B] (a : B → Γ(C, U)),
        Submodule.map
          ((Algebra.linearMap Γ(C, U) (↑C.functionField : Type u)).restrictScalars K)
          (Submodule.span K (Set.range a)) = LSpace (Finsupp.single P (n : ℤ)) →
        ∃ r : Finset (MvPolynomial B K),
          Function.Surjective (aeval a : MvPolynomial B K →ₐ[K] Γ(C, U)) ∧
          RingHom.ker (aeval a : MvPolynomial B K →ₐ[K] Γ(C, U)).toRingHom =
            Ideal.span (↑r : Set (MvPolynomial B K)) := by
    have h : U = U₀ := SetLike.coe_injective (hU.trans hU₀.symm)
    subst U
    exact hN
  refine ⟨N, ?_⟩
  intro n hn hpos I U hAlg hMod B hB hI b a f
  have hU : (U : Set C) = {pointOfPlace c P}ᶜ :=
    markedPoleComplement_eq_placeComplement c σ P hP n hpos
  have hEq : U = U₀ := SetLike.coe_injective (hU.trans hU₀.symm)
  let hNonempty : Nonempty U := hEq.symm ▸ (inferInstance : Nonempty U₀)
  let : Nonempty I.supportComplement := hNonempty
  obtain ⟨P', hP', _, _, hSpan⟩ := markedPoleSectionBasis_affineChart c σ hσ n hpos I rfl hI b
  have hPlace : P' = P := pointOfPlace_injective c (hP'.symm.trans hP)
  exact hTransfer U hU n hn B a (hPlace ▸ hSpan)

end AnabelianGeometry.WeightFiltration
