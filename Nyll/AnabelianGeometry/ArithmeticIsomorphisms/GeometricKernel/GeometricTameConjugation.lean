/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaArithmeticGeometricKernel
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.ProCGroups.Topologies.Conjugation

/-! # Conjugation on the geometric tame kernel and on its mixed quotient -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u v

/-- The exact geometric kernel comparison carries the arithmetic action
through the tame projection and then through the mixed quotient. -/
theorem exists_geometricConjugation_of_arithmeticKernel
    {G T P : Type u} {Γ : Type v} [Group G] [Group T] [Group P] [Group Γ]
    [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace P] [TopologicalSpace Γ]
    [IsTopologicalGroup T] [IsTopologicalGroup P] [CompactSpace T] [CompactSpace P]
    [T2Space P] [T2Space Γ]
    (π : P →ₜ* Γ) (e : T ≃ₜ* π.ker)
    (q : G →ₜ* T) (f : G →ₜ* P)
    (he : ∀ x, (e (q x) : P) = f x)
    (d : G ≃ₜ* G) (a : P) (hd : ∀ x, f (d x) = a * f x * a⁻¹) (sigma : Set ℕ) :
    let E := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
    let b := arithmeticMk sigma π.ker a
    ∃ D : T ≃ₜ* T,
      (∀ x, q (d x) = D (q x)) ∧
      ∀ z, E (MixedAbelianProSigma.congr sigma D z) = MulAut.conjNormal b (E z) := by
  intro E b
  let D := (e.trans (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.ker a)).trans e.symm
  have hD (x : T) : e (D x) = MulAut.conjNormal a (e x) :=
    e.apply_symm_apply (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.ker a (e x))
  refine ⟨D, ?_, ?_⟩
  · intro x
    apply e.injective
    apply Subtype.ext
    rw [he, hD]
    change f (d x) = a * (e (q x) : P) * a⁻¹
    rw [he]
    exact hd x
  · intro z
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma T) z
    apply Subtype.ext
    have hE (x : T) : (E (mk sigma x) : ArithmeticQuotient sigma π.ker) =
        arithmeticMk sigma π.ker (e x) := by
      change (arithmeticGeometricKernelEquiv sigma π
        (MixedAbelianProSigma.congr sigma e (mk sigma x)) : ArithmeticQuotient sigma π.ker) = _
      rw [MixedAbelianProSigma.congr_apply_mk, arithmeticGeometricKernelEquiv_apply_mk]
    change (E (MixedAbelianProSigma.congr sigma D (mk sigma v)) :
        ArithmeticQuotient sigma π.ker) =
      b * (E (mk sigma v) : ArithmeticQuotient sigma π.ker) * b⁻¹
    rw [MixedAbelianProSigma.congr_apply_mk, hE, hE, hD]
    change arithmeticMk sigma π.ker (a * (e v : P) * a⁻¹) = _
    rw [map_mul, map_mul, map_inv]

end AnabelianGeometry.ArithmeticIsomorphisms
