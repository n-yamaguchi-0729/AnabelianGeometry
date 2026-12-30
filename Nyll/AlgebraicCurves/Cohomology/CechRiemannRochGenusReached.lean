/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.IndexOfSpecialtyEqFinrankH1
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.RiemannGenusReachedAtEq
public import Nyll.AlgebraicCurves.Cohomology.FiniteH1GenusReached
public import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1Bijective

/-! # Riemann–Roch for realizations of two-chart cohomology -/

@[expose] public section

namespace AlgebraicCurve

/-- Transfer the adelic dimensions to any pair of spaces computed by the
divisor Čech complex. The degree-zero and degree-one comparisons are independent. -/
theorem twoChartDimensions {K F : Type*} [Field K] [Field F]
    [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F)
    {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (a : A ≃ₗ[K] cechH0 S₀ S₁ D) (b : B ≃ₗ[K] cechH1 S₀ S₁ D) :
    FiniteDimensional K A ∧ Module.Finite K B ∧
      Module.finrank K A = ell D ∧
      Module.finrank K B = indexOfSpecialty D ∧
      (Module.finrank K A : ℤ) - Module.finrank K B
        = Divisor.degree D + 1 - γ ∧
      (D₀ ≤ D → Subsingleton B) := by
  have : Nonempty (Place K F) := ⟨h₀.choose⟩
  let sections := a.trans (cechH0Equiv hcover D)
  let principal := b.trans (LinearEquiv.ofBijective (cechH1ToH1 hcover D)
    (cechH1ToH1_bijective h hcover h₀ h₁ D))
  have : Module.Finite K (LSpace D) := finiteDimensional_lSpace D
  have : Module.Finite K (H1 D) := finite_H1_of_genusReached h D
  have dimA : Module.finrank K A = ell D := sections.finrank_eq
  have dimB := principal.finrank_eq.trans (indexOfSpecialty_eq_finrank_H1 D).symm
  refine ⟨Module.Finite.equiv sections.symm, Module.Finite.equiv principal.symm, dimA, dimB,
    ?_, fun hD => ?_⟩
  · rw [dimA, dimB]
    have formula := (indexOfSpecialty_eq_of_genusReached h D).2
    omega
  · have vanishes := (h.degree_sub_ell_eq_iff D).mp (h.eq_of_ge hD)
    have : Subsingleton (H1 D) := Module.finrank_zero_iff.mp
      ((indexOfSpecialty_eq_finrank_H1 D).symm.trans vanishes)
    exact principal.injective.subsingleton

theorem cechRiemannRoch_of_genusReached {K F : Type*} [Field K] [Field F]
    [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ) (h₀ : ∃ v, v ∉ S₀) (h₁ : ∃ v, v ∉ S₁)
    (D : Divisor K F) :
    FiniteDimensional K ↥(cechH0 S₀ S₁ D) ∧ Module.Finite K (cechH1 S₀ S₁ D) ∧
      Module.finrank K ↥(cechH0 S₀ S₁ D) = ell D ∧
      Module.finrank K (cechH1 S₀ S₁ D) = indexOfSpecialty D ∧
      (Module.finrank K ↥(cechH0 S₀ S₁ D) : ℤ) - Module.finrank K (cechH1 S₀ S₁ D)
        = Divisor.degree D + 1 - γ ∧
      (D₀ ≤ D → Subsingleton (cechH1 S₀ S₁ D)) :=
  twoChartDimensions h hcover h₀ h₁ D (LinearEquiv.refl K _) (LinearEquiv.refl K _)

end AlgebraicCurve
