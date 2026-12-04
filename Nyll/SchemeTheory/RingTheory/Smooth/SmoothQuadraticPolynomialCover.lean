/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Smoothness of a quadratic cover with squarefree branch polynomial -/

@[expose] public section

noncomputable section

open Polynomial

namespace Algebra

universe u

private theorem hom_eval₂_sq_sub_C {R S : Type u} [CommRing R] [CommRing S]
    (f : R) (m : R →+* S) (y : S) :
    (X ^ 2 - C f).eval₂ m y = y ^ 2 - m f := by
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]

/-- In characteristic different from two, `y² = f(x)` is smooth over the
coefficient field if the branch polynomial `f` is separable. -/
theorem smooth_adjoinRoot_X_sq_sub_C_of_separable
    {K : Type u} [Field K] (h₂ : (2 : K) ≠ 0) (f : K[X]) (hf : f.Separable) :
    Smooth K (AdjoinRoot ((X : K[X][X]) ^ 2 - C f)) := by
  let q : K[X][X] := X ^ 2 - C f
  let A := AdjoinRoot q
  let Xmap : K[X] →ₐ[K] A := IsScalarTower.toAlgHom K K[X] A
  have hrel : AdjoinRoot.root q ^ 2 = Xmap f :=
    sub_eq_zero.mp ((hom_eval₂_sq_sub_C f (AdjoinRoot.of q) (AdjoinRoot.root q)).symm.trans
      (AdjoinRoot.eval₂_root q))
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, inferInstance⟩
  intro B _ _ I hI m
  let red := Ideal.Quotient.mkₐ K I
  let mX := m.comp Xmap
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := I) (mX X)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := I) (m (AdjoinRoot.root q))
  change red x = mX X at hx
  change red y = m (AdjoinRoot.root q) at hy
  have hX : aeval (red x) = mX := by
    apply Polynomial.algHom_ext
    simpa only [aeval_X] using hx
  have hxy : red y ^ 2 = f.aeval (red x) := by
    rw [hy, hX, ← map_pow]
    exact congrArg m hrel
  let ε := y ^ 2 - f.aeval x
  have hε : ε ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change red ε = 0
    rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, hxy, sub_self]
  have hε2 : ε ^ 2 = 0 := by
    have hmem : ε ^ 2 ∈ I ^ 2 := by
      simpa only [pow_two] using (Ideal.mul_mem_mul hε hε : ε * ε ∈ I * I)
    rwa [hI, Ideal.mem_bot] at hmem
  obtain ⟨a, b, hab⟩ := hf
  let a₀ := a.aeval x
  let b₀ := b.aeval x
  have hab₀ : a₀ * f.aeval x + b₀ * f.derivative.aeval x = 1 := by
    simpa only [map_add, map_mul, map_one, a₀, b₀] using congrArg (aeval x) hab
  let h := algebraMap K B ((2 : K)⁻¹)
  have hB : 2 * h = 1 := by
    change (2 : B) * algebraMap K B ((2 : K)⁻¹) = 1
    rw [← map_ofNat (algebraMap K B) 2, ← map_mul, mul_inv_cancel₀ h₂, map_one]
  let dx := b₀ * ε
  let dy := -h * a₀ * y * ε
  have hdx : dx ^ 2 = 0 := by rw [mul_pow, hε2, mul_zero]
  have hdy : dy ^ 2 = 0 := by rw [mul_pow, hε2, mul_zero]
  let Xnew : K[X] →ₐ[K] B := aeval (x + dx)
  have hroot : q.eval₂ (Xnew : K[X] →+* B) (y + dy) = 0 := by
    rw [show q = X ^ 2 - C f from rfl, hom_eval₂_sq_sub_C]
    change (y + dy) ^ 2 - f.aeval (x + dx) = 0
    rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ hdx]
    calc
      _ = ε + (2 * y * dy + dy ^ 2) - f.derivative.aeval x * dx := by
        dsimp only [ε]
        ring
      _ = ε - (a₀ * y ^ 2 + b₀ * f.derivative.aeval x) * ε := by
        rw [hdy]
        dsimp only [dx, dy]
        linear_combination -a₀ * y ^ 2 * ε * hB
      _ = -a₀ * ε ^ 2 := by
        dsimp only [ε]
        linear_combination -(y ^ 2 - f.aeval x) * hab₀
      _ = 0 := by rw [hε2, mul_zero]
  let g := AdjoinRoot.liftAlgHom q Xnew (y + dy) hroot
  have hz : red ε = 0 := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hε
  have hdx₀ : red dx = 0 := by rw [map_mul, hz, mul_zero]
  have hdy₀ : red dy = 0 := by rw [map_mul, hz, mul_zero]
  have hx' : red (x + dx) = mX X := by rw [map_add, hdx₀, add_zero]; exact hx
  have hy' : red (y + dy) = m (AdjoinRoot.root q) := by rw [map_add, hdy₀, add_zero]; exact hy
  refine ⟨g, ?_⟩
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    change red (g (AdjoinRoot.of q X)) = mX X
    exact (congrArg red (AdjoinRoot.liftAlgHom_of q Xnew (y + dy) hroot X)).trans
      (by simpa only [Xnew, aeval_X] using hx')
  · change red (g (AdjoinRoot.root q)) = m (AdjoinRoot.root q)
    exact (congrArg red (AdjoinRoot.liftAlgHom_root q Xnew (y + dy) hroot)).trans hy'

end Algebra
