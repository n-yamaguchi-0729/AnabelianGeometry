/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Ultrapower
public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.SimpleRoots
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Separable elements in an ultrapower of a purely inseparable extension

A germ separable over the embedded ultrapower satisfies a polynomial
equation with nonvanishing derivative. Its representatives are therefore
separable over the ground field almost everywhere. In a purely inseparable
extension they come from the ground field. No uniform bound on the
inseparability exponents of arbitrary representatives is required.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {I K L : Type*} [Field K] [Field L] [Algebra K L] {D : Ultrafilter I}

/-- A polynomial over the embedded ground-field ultrapower can be represented
by polynomials over the ground field, preserving the evaluations of the
polynomial and of its derivative at a prescribed germ. -/
theorem exists_polynomial_representatives_with_derivative (z : I → L)
    (P : Polynomial (germMap (K := K) (E := L) D).fieldRange) :
    ∃ Q : I → Polynomial K,
      aeval (Germ.coeRingHom D.toFilter z) P =
        Germ.coeRingHom D.toFilter (fun i ↦ aeval (z i) (Q i)) ∧
      aeval (Germ.coeRingHom D.toFilter z) (derivative P) =
        Germ.coeRingHom D.toFilter (fun i ↦ aeval (z i) (derivative (Q i))) := by
  induction P using Polynomial.induction_on with
  | C c =>
    obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.mp c.property
    induction b using Germ.inductionOn with
    | _ a =>
      refine ⟨fun i ↦ C (a i), ?_, ?_⟩
      · simp only [aeval_C]
        exact hb.symm
      · simp only [derivative_C, map_zero]
        rfl
  | add P R hp hr =>
    obtain ⟨Q, hQ, hQ'⟩ := hp
    obtain ⟨S, hS, hS'⟩ := hr
    refine ⟨fun i ↦ Q i + S i, ?_, ?_⟩
    · simp only [map_add, hQ, hS]
      rfl
    · simp only [map_add, hQ', hS']
      rfl
  | monomial n a ih =>
    obtain ⟨Q, hQ, hQ'⟩ := ih
    rw [pow_succ, ← mul_assoc]
    refine ⟨fun i ↦ Q i * X, ?_, ?_⟩
    · rw [map_mul, aeval_X, hQ]
      simp only [map_mul, aeval_X]
      rfl
    · rw [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X, hQ', hQ]
      simp only [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X]
      rfl

/-- A representative of a separable germ takes separable values almost everywhere. -/
theorem eventually_isSeparable_of_isSeparable_germ {z : I → L}
    (h : IsSeparable (germMap (K := K) (E := L) D).fieldRange
      (Germ.coeRingHom D.toFilter z)) :
    ∀ᶠ i in D.toFilter, IsSeparable K (z i) := by
  let A := (germMap (K := K) (E := L) D).fieldRange
  let b := Germ.coeRingHom D.toFilter z
  have hp : aeval b (minpoly A b) = 0 := minpoly.aeval _ _
  have hd : aeval b (derivative (minpoly A b)) ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero h hp
  obtain ⟨Q, hQ, hQ'⟩ := exists_polynomial_representatives_with_derivative z (minpoly A b)
  have h0 : ∀ᶠ i in D.toFilter, aeval (z i) (Q i) = 0 := Germ.coe_eq.mp (hQ.symm.trans hp)
  have hne : ∀ᶠ i in D.toFilter, aeval (z i) (derivative (Q i)) ≠ 0 :=
    (germ_ne_zero_iff D _).mp fun he ↦ hd (hQ'.trans he)
  filter_upwards [h0, hne] with i hi hi'
  exact RationalDescent.isSeparable_of_simple_root hi hi'

/-- Relative separable closedness is preserved in ultrapowers. -/
theorem mem_germMap_of_relatively_closed
    (hc : ∀ z : L, IsSeparable K z → ∃ c : K, algebraMap K L c = z)
    {b : Germ D.toFilter L}
    (h : IsSeparable (germMap (K := K) (E := L) D).fieldRange b) :
    b ∈ (germMap (K := K) (E := L) D).fieldRange := by
  induction b using Germ.inductionOn with
  | _ z =>
    have hsep := eventually_isSeparable_of_isSeparable_germ (z := z) h
    have hr (i : I) (h : IsSeparable K (z i)) : ∃ c : K, algebraMap K L c = z i :=
      hc (z i) h
    choose! g hg using hr
    exact AlgHom.mem_fieldRange.mpr ⟨Germ.coeRingHom D.toFilter g,
      Germ.coe_eq.mpr (hsep.mono hg)⟩

/-- The embedded ultrapower is relatively separably closed in an ultrapower
of a purely inseparable extension. -/
theorem mem_germMap_of_isSeparable [IsPurelyInseparable K L] {b : Germ D.toFilter L}
    (h : IsSeparable (germMap (K := K) (E := L) D).fieldRange b) :
    b ∈ (germMap (K := K) (E := L) D).fieldRange :=
  mem_germMap_of_relatively_closed (IsPurelyInseparable.inseparable K) h

end HilbertianFields
