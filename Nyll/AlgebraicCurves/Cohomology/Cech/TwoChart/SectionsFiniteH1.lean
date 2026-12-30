/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Adjoin.Basic

/-! # A finite presentation of the first Čech quotient

On the first chart test all iterates of the inverse coordinate at once.
This test defines a submodule stable under the forward coordinate.
For a finite family of generators all tests past a finite prefix vanish
in the quotient, by extension to the second chart.
-/

public section

universe u v w

namespace TwoChartCech.Sections

variable {R : Type u} [CommRing R]

theorem span_le_of_stable {A : Type*} [CommRing A] [Algebra R A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (a : A) (P : Submodule R M) (stable : ∀ m ∈ P, a • m ∈ P)
    {s : Set M} (contains : s ⊆ P) :
    ∀ m ∈ Submodule.span (Algebra.adjoin R ({a} : Set A)) s, m ∈ P := by
  have closed (b : A) (hb : b ∈ Algebra.adjoin R ({a} : Set A)) : ∀ m ∈ P, b • m ∈ P := by
    induction hb using Algebra.adjoin_induction with
    | mem b hb => exact (Set.mem_singleton_iff.mp hb).symm ▸ stable
    | algebraMap r =>
      intro m hm
      rw [IsScalarTower.algebraMap_smul A]
      exact P.smul_mem r hm
    | add b c _ _ h k =>
      intro m hm
      rw [add_smul]
      exact P.add_mem (h _ hm) (k _ hm)
    | mul b c _ _ h k =>
      intro m hm
      rw [mul_smul]
      exact h _ (k _ hm)
  intro m hm
  induction hm using Submodule.span_induction with
  | mem m h => exact contains h
  | zero => exact P.zero_mem
  | add _ _ _ _ h k => exact P.add_mem h k
  | smul b _ _ ih => exact closed b.val b.property _ ih

theorem finite_H1_of_shift {𝒰 : Cover.{u, v} R} (S : Sections.{u, v, w} 𝒰)
    (X : S.M0 → S.M0) (Y : ℕ → S.M01 →ₗ[R] S.M01)
    (start : ∀ a, Y 0 a = a)
    (cancel : ∀ n a, Y (n + 1) (S.r0 (X a)) = Y n (S.r0 a))
    (cover : ∀ m, ∃ n a, Y n (S.r0 a) = m)
    (tail : ∀ m, ∃ n, ∀ k ≥ n, Y k m ∈ LinearMap.range S.r1)
    {ι : Type*} [Finite ι] (g : ι → S.M0)
    (generate : ∀ P : Submodule R S.M0, (∀ i, g i ∈ P) → (∀ a ∈ P, X a ∈ P) → P = ⊤) :
    Module.Finite R S.H1 := by
  classical
  let q := (LinearMap.range S.cechDiff).mkQ
  choose n bound using fun i => tail (S.r0 (g i))
  let h (j : Σ i, Fin (n i)) := q (Y j.2 (S.r0 (g j.1)))
  let W := Submodule.span R (Set.range h)
  let P := ⨅ k, W.comap (q.comp ((Y k).comp S.r0))
  have test (a) : a ∈ P ↔ ∀ k, q (Y k (S.r0 a)) ∈ W := Submodule.mem_iInf _
  have zero (z) (hz : z ∈ LinearMap.range S.cechDiff) : q z ∈ W :=
    (show q z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz).symm ▸ W.zero_mem
  have all : P = ⊤ := by
    apply generate
    · intro i
      apply (test _).mpr
      intro k
      rcases lt_or_ge k (n i) with lt | ge
      · exact Submodule.subset_span ⟨⟨i, ⟨k, lt⟩⟩, rfl⟩
      obtain ⟨b, hb⟩ := bound i k ge
      exact zero _ ⟨(0, b), by rw [cechDiff_apply, map_zero, sub_zero, hb]⟩
    · intro a ha
      apply (test _).mpr
      rintro (_ | k)
      · rw [start]
        exact zero _ ⟨(-X a, 0), by rw [cechDiff_apply, map_zero, map_neg, zero_sub, neg_neg]⟩
      · rw [cancel]
        exact (test a).mp ha k
  have full : W = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range S.cechDiff) z
    obtain ⟨k, a, rfl⟩ := cover m
    exact (test a).mp (all.symm ▸ Submodule.mem_top) k
  exact ⟨full ▸ (show W.FG from Submodule.fg_span (Set.finite_range h))⟩

theorem finite_H1_of_chartFinite
    {R : Type u} [CommRing R] {𝒰 : TwoChartCech.Cover.{u, u} R}
    (S : TwoChartCech.Sections.{u, u, u} 𝒰)
    (f : 𝒰.A0) (g : 𝒰.A1) (hfg : 𝒰.ρ0 f * 𝒰.ρ1 g = 1)
    (hfin0 : Module.Finite (Algebra.adjoin R ({f} : Set 𝒰.A0)) S.M0)
    (hloc0 : ∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ0 f) ^ n • m ∈ LinearMap.range S.r0)
    (hloc1 : ∀ m : S.M01, ∃ n : ℕ, (𝒰.ρ1 g) ^ n • m ∈ LinearMap.range S.r1) :
    Module.Finite R S.H1 := by
  obtain ⟨G, span⟩ := Module.finite_def.mp hfin0
  let Y (n : ℕ) : S.M01 →ₗ[R] S.M01 := 𝒰.ρ1 g ^ n • LinearMap.id
  have act (n) (m) : Y n m = 𝒰.ρ1 g ^ n • m := rfl
  have inv : 𝒰.ρ1 g * 𝒰.ρ0 f = 1 := (mul_comm _ _).trans hfg
  refine S.finite_H1_of_shift (f • ·) Y (fun a => by rw [act, pow_zero, one_smul])
    ?_ ?_ ?_ (fun a : G => a.val) ?_
  · intro n a
    rw [act, act, S.r0_smul, ← mul_smul, pow_succ, mul_assoc, inv, mul_one]
  · intro m
    obtain ⟨n, a, ha⟩ := hloc0 m
    exact ⟨n, a, by rw [act, ha, ← mul_smul, ← mul_pow, inv, one_pow, one_smul]⟩
  · intro m
    obtain ⟨n, b, hb⟩ := hloc1 m
    refine ⟨n, fun k hk => ⟨g ^ (k - n) • b, ?_⟩⟩
    rw [S.r1_smul, map_pow, hb, ← mul_smul, ← pow_add, Nat.sub_add_cancel hk, act]
  · intro P mem step
    exact eq_top_iff.mpr fun a ha => span_le_of_stable f P step
      (s := (G : Set S.M0)) (fun x hx => mem ⟨x, hx⟩) a (span.symm ▸ ha)

end TwoChartCech.Sections
