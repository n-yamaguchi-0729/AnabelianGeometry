/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.SectionRootNormalization

/-! # The reduced boundary on a product of relative Kummer charts -/

public section

noncomputable section

open Polynomial

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Setting the roots equal to zero on the individual charts gives
exactly the reduced inverse image of the original section. The exponent
of the full root kills every element of the radical modulo the section. -/
theorem exists_rootChartProduct_reducedBoundaryAlgEquiv
    (A : Type u) [CommRing A] (a : A) [IsReduced (A ⧸ Ideal.span {a})]
    {I : Type u} (m : I → ℕ) (n : ℕ) (hn : 0 < n) (hm : ∀ i, 0 < m i ∧ m i ∣ n) :
    let D (i : I) := AdjoinRoot (X ^ m i - C a)
    let P := (i : I) → D i
    let J : Ideal P := Ideal.span {algebraMap A P a}
    Nonempty ((P ⧸ J.radical) ≃ₐ[A] (I → A ⧸ Ideal.span {a})) := by
  classical
  intro D P J
  let Q := A ⧸ Ideal.span {a}
  let z (i : I) : D i := AdjoinRoot.root (X ^ m i - C a)
  let K (i : I) : Ideal (D i) := Ideal.span {z i}
  let e (i : I) : (D i ⧸ K i) ≃+* Q := adjoinRootQuotientRootEquiv (hm i).1 a
  let eAlg (i : I) : (D i ⧸ K i) ≃ₐ[A] Q :=
    { e i with commutes' := fun b ↦ adjoinRootQuotientRootEquiv_mk_of (hm i).1 a b }
  let f₀ (i : I) : D i →ₐ[A] Q := (eAlg i).toAlgHom.comp (Ideal.Quotient.mkₐ A (K i))
  let f : P →ₐ[A] (I → Q) := AlgHom.pi fun i ↦ (f₀ i).comp (Pi.evalAlgHom A D i)
  have hf₀ (i : I) : Function.Surjective (f₀ i) :=
    (eAlg i).surjective.comp Ideal.Quotient.mk_surjective
  have hf : Function.Surjective f := by
    intro y
    choose x hx using fun i ↦ hf₀ i (y i)
    exact ⟨x, funext hx⟩
  have div_pow (i : I) (x : D i) (hx : x ∈ K i) : algebraMap A (D i) a ∣ x ^ n := by
    have hmem : x ^ m i ∈ K i ^ m i := Ideal.pow_mem_pow hx _
    have hsection : K i ^ m i = Ideal.span {algebraMap A (D i) a} := by
      change (Ideal.span {z i}) ^ m i = _
      rw [Ideal.span_singleton_pow]
      congr 2
      exact adjoinRoot_root_pow (m i) a
    rw [hsection] at hmem
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_dvd hn (hm i).2)
    rw [hk, pow_add]
    exact dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp hmem) _
  have hfa : f (algebraMap A P a) = 0 := by
    funext i
    change f₀ i (algebraMap A (D i) a) = 0
    rw [(f₀ i).commutes]
    exact Ideal.Quotient.mk_singleton_self a
  have hker : RingHom.ker f.toRingHom = J.radical := by
    ext x
    change f x = 0 ↔ x ∈ J.radical
    rw [Ideal.mem_radical_iff]
    constructor
    · intro hx
      refine ⟨n, Ideal.mem_span_singleton.mpr ?_⟩
      have h (i : I) : algebraMap A (D i) a ∣ (x i) ^ n := by
        apply div_pow
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply (e i).injective
        rw [map_zero]
        exact congrFun hx i
      choose y hy using h
      exact ⟨y, funext hy⟩
    · rintro ⟨k, hk⟩
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hk
      funext i
      apply IsNilpotent.eq_zero
      refine ⟨k, ?_⟩
      change (f x ^ k) i = 0
      rw [← map_pow, hy, map_mul, hfa, zero_mul]
      rfl
  exact ⟨(Ideal.quotientEquivAlgOfEq A hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hf)⟩

end EtaleFundamentalGroups.Kummer
