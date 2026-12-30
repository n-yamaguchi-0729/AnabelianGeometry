/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.Ring

/-! # Nonzero tangent functionals at rational points -/

public section

namespace AlgebraicCurve.Constructible

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A nonzero cotangent space at a rational character yields a nonzero
linear functional satisfying the product rule at that character. -/
theorem exists_tangent_of_nontrivial_cotangent (e : A →ₐ[K] K)
    (h : Nontrivial (RingHom.ker e.toRingHom).Cotangent) :
    ∃ δ : A →ₗ[K] K, δ ≠ 0 ∧ ∀ a b, δ (a * b) = e a * δ b + e b * δ a := by
  let I := RingHom.ker e.toRingHom
  let p : A →ₗ[K] A := LinearMap.id - (Algebra.linearMap K A).comp e.toLinearMap
  have hp (a : A) : p a ∈ I := by
    change e (a - algebraMap K A (e a)) = 0
    rw [map_sub, e.commutes, Algebra.algebraMap_self_apply, sub_self]
  let u : A →ₗ[K] I := p.codRestrict (I.restrictScalars K) hp
  have hu (a : I) : u a.val = a := by
    apply Subtype.ext
    change a.val - algebraMap K A (e a.val) = a.val
    rw [show e a.val = 0 from a.property, map_zero, sub_zero]
  obtain ⟨v, hv⟩ := exists_ne (0 : I.Cotangent)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hv
  let g : I →ₗ[K] K := f.comp (I.toCotangent.restrictScalars K)
  refine ⟨g.comp u, ?_, fun a b => ?_⟩
  · intro he
    obtain ⟨a, rfl⟩ := I.toCotangent_surjective v
    apply hf
    change g a = 0
    have he' := DFunLike.congr_fun he a.val
    rwa [LinearMap.comp_apply, hu, LinearMap.zero_apply] at he'
  · have he : I.toCotangent (u (a * b)) = I.toCotangent (e a • u b + e b • u a) := by
      apply I.toCotangent_eq.mpr
      rw [pow_two]
      have hid : (u (a * b)).val - (e a • u b + e b • u a : I).val = p a * p b := by
        change a * b - algebraMap K A (e (a * b)) -
            (e a • (b - algebraMap K A (e b)) + e b • (a - algebraMap K A (e a))) =
          (a - algebraMap K A (e a)) * (b - algebraMap K A (e b))
        rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
        ring
      rw [hid]
      exact Ideal.mul_mem_mul (hp a) (hp b)
    have hg : g (u (a * b)) = g (e a • u b + e b • u a) := congrArg f he
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hg
    exact hg

end AlgebraicCurve.Constructible
