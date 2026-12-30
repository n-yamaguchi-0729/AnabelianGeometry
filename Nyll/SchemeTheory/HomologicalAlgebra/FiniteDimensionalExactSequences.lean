/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.Algebra.Exact.Sequence
import StacksFrontier.RingTheory.Ext.DerivedHomFiniteness
import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv

/-! # Dimensions of cohomology groups via maps of kernels and quotients -/

@[expose] public section

universe u v

open LinearMap

namespace DimensionSquare

variable {k : Type u} [Field k] {A B C D : Type v}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
  {d : A →ₗ[k] B} {e : C →ₗ[k] D} {f : A →ₗ[k] C} {g : B →ₗ[k] D}
  (h : g ∘ₗ d = e ∘ₗ f)

/-- The map of kernels induced by a commutative square. -/
def cycles : ker d →ₗ[k] ker e :=
  f.restrict fun x hx => mem_ker.mpr <| by
    rw [← comp_apply, ← h, comp_apply, mem_ker.mp hx, map_zero]

include h in
theorem boundaries : range d ≤ (range e).comap g := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, (LinearMap.congr_fun h x).symm⟩

end DimensionSquare

open DimensionSquare

theorem LinearMap.finrank_ker_eq_and_finrank_add_finrank_eq_of_quasiIso
    {A : Type u} [Field A]
    (K : ℕ → Type v) [∀ i, AddCommGroup (K i)] [∀ i, Module A (K i)] [∀ i, Module.Finite A (K i)]
    (δ : ∀ i, K i →ₗ[A] K (i + 1))
    (C : ℕ → Type v) [∀ i, AddCommGroup (C i)] [∀ i, Module A (C i)] (d : ∀ i, C i →ₗ[A] C (i + 1))
    (φ : ∀ i, K i →ₗ[A] C i) (hφ : ∀ i, d i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
    (h0inj : ∀ x : K 0, δ 0 x = 0 → φ 0 x = 0 → x = 0)
    (h0surj : ∀ y : C 0, d 0 y = 0 → ∃ x : K 0, δ 0 x = 0 ∧ φ 0 x = y)
    (hinj : ∀ (i : ℕ) (x : K (i + 1)), δ (i + 1) x = 0 → φ (i + 1) x ∈ LinearMap.range (d i) →
      x ∈ LinearMap.range (δ i))
    (hsurj : ∀ (i : ℕ) (y : C (i + 1)), d (i + 1) y = 0 →
      ∃ x : K (i + 1), δ (i + 1) x = 0 ∧ φ (i + 1) x - y ∈ LinearMap.range (d i)) :
    Module.finrank A ↥(LinearMap.ker (d 0)) = Module.finrank A ↥(LinearMap.ker (δ 0)) ∧
      ∀ (i : ℕ) (H : Type v) [AddCommGroup H] [Module A H] (ψ : ↥(LinearMap.ker (d (i + 1))) →ₗ[A]
        H),
        Function.Surjective ψ →
        LinearMap.ker ψ = (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype →
        Module.finrank A H +
            Module.finrank A ↥((LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) =
          Module.finrank A ↥(LinearMap.ker (δ (i + 1))) := by
  let Z := fun i => cycles (hφ i).symm
  constructor
  · refine (LinearEquiv.ofBijective (Z 0) ⟨?_, ?_⟩).symm.finrank_eq
    · exact (injective_iff_map_eq_zero _).mpr fun x hx =>
        Subtype.ext (h0inj _ (mem_ker.mp x.property) (congrArg Subtype.val hx))
    · intro y
      obtain ⟨x, hx, e⟩ := h0surj _ (mem_ker.mp y.property)
      exact ⟨⟨x, mem_ker.mpr hx⟩, Subtype.ext e⟩
  · intro i H _ _ ψ onto hker
    let U := (range (δ i)).comap (ker (δ (i + 1))).subtype
    let V := (range (d i)).comap (ker (d (i + 1))).subtype
    let F := U.mapQ V (Z (i + 1)) (fun _ hx => boundaries (hφ i).symm hx)
    have bij : Function.Bijective F := by
      constructor
      · refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
        obtain ⟨x, rfl⟩ := U.mkQ_surjective a
        exact (Submodule.Quotient.mk_eq_zero U).mpr
          (hinj i x (mem_ker.mp x.property)
            ((Submodule.Quotient.mk_eq_zero V).mp
              (show V.mkQ (Z (i + 1) x) = 0 from ha)))
      · intro b
        obtain ⟨y, rfl⟩ := V.mkQ_surjective b
        obtain ⟨x, hx, he⟩ := hsurj i y (mem_ker.mp y.property)
        let z : ker (δ (i + 1)) := ⟨x, mem_ker.mpr hx⟩
        refine ⟨U.mkQ z, ?_⟩
        change V.mkQ (Z (i + 1) z) = V.mkQ y
        rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero V).mpr he
    let E := (LinearEquiv.ofBijective F bij).trans
      ((Submodule.quotEquivOfEq V _ hker.symm).trans (ψ.quotKerEquivOfSurjective onto))
    rw [← E.finrank_eq]
    exact U.finrank_quotient_add_finrank

theorem LinearMap.finrank_ker_sub_finrank_quotient_range_eq_add_of_exact
    {k : Type u} [Field k]
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type v}
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃]
    [AddCommGroup B₁] [Module k B₁] [AddCommGroup B₂] [Module k B₂] [AddCommGroup B₃] [Module k B₃]
    (d₁ : A₁ →ₗ[k] B₁) (d₂ : A₂ →ₗ[k] B₂) (d₃ : A₃ →ₗ[k] B₃)
    (f₁ : A₁ →ₗ[k] A₂) (f₂ : A₂ →ₗ[k] A₃) (g₁ : B₁ →ₗ[k] B₂) (g₂ : B₂ →ₗ[k] B₃)
    (hf₁ : Function.Injective f₁) (hf : Function.Exact f₁ f₂) (hf₂ : Function.Surjective f₂)
    (hg₁ : Function.Injective g₁) (hg : Function.Exact g₁ g₂) (hg₂ : Function.Surjective g₂)
    (h₁ : g₁ ∘ₗ d₁ = d₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ d₂ = d₃ ∘ₗ f₂)
    [FiniteDimensional k (LinearMap.ker d₁)] [FiniteDimensional k (B₁ ⧸ LinearMap.range d₁)]
    [FiniteDimensional k (LinearMap.ker d₃)] [FiniteDimensional k (B₃ ⧸ LinearMap.range d₃)] :
    FiniteDimensional k (LinearMap.ker d₂) ∧ FiniteDimensional k (B₂ ⧸ LinearMap.range d₂) ∧
    (Module.finrank k (LinearMap.ker d₂) : ℤ) - Module.finrank k (B₂ ⧸ LinearMap.range d₂)
      = ((Module.finrank k (LinearMap.ker d₁) : ℤ) - Module.finrank k (B₁ ⧸ LinearMap.range d₁))
        + ((Module.finrank k (LinearMap.ker d₃) : ℤ) - Module.finrank k (B₃ ⧸ LinearMap.range
          d₃)) := by
  let l := cycles h₁
  let r := cycles h₂
  let p := (range d₁).mapQ (range d₂) g₁ (boundaries h₁)
  let q := (range d₂).mapQ (range d₃) g₂ (boundaries h₂)
  have kernels : Function.Exact l r := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hf x.val).mp (congrArg Subtype.val hx)
      refine ⟨⟨y, mem_ker.mpr (hg₁ ?_)⟩, Subtype.ext hy⟩
      rw [← comp_apply, h₁, comp_apply, hy, mem_ker.mp x.property, map_zero]
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((hf _).mpr ⟨y.val, rfl⟩)
  have quotients : Function.Exact p q := by
    apply (hg.exact_mapQ_iff (boundaries h₁) (boundaries h₂)).mpr
    rintro _ ⟨_, x, rfl⟩
    obtain ⟨y, rfl⟩ := hf₂ x
    exact ⟨d₂ y, ⟨y, rfl⟩, LinearMap.congr_fun h₂ y⟩
  have first : Function.Injective l :=
    fun _ _ h => Subtype.ext (hf₁ (congrArg Subtype.val h))
  have last : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := (range d₃).mkQ_surjective z
    obtain ⟨x, rfl⟩ := hg₂ y
    exact ⟨(range d₂).mkQ x, rfl⟩
  have hk := StacksDraft.DerivedHomFiniteness.module_finite_of_exact l r (fun x => (kernels x).mp)
  have hq := StacksDraft.DerivedHomFiniteness.module_finite_of_exact p q (fun x => (quotients x).mp)
  refine ⟨hk, hq, ?_⟩
  have before := SnakeLemma.exact_δ'_right d₁ d₂ d₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂
    _ (exact_subtype_ker_map d₂) _ (exact_subtype_ker_map d₃) _ (exact_map_mkQ_range d₁)
    hf₂ hg₁ r (LinearMap.ext fun _ => rfl) Subtype.val_injective
  have after := SnakeLemma.exact_δ'_left d₁ d₂ d₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂
    _ (exact_subtype_ker_map d₃) _ (exact_map_mkQ_range d₁) _ (exact_map_mkQ_range d₂)
    hf₂ hg₁ p (LinearMap.ext fun _ => rfl) (range d₁).mkQ_surjective
  have balance := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six
    l r _ p q first kernels before after quotients last
  omega

/-- Componentwise linear equivalences commuting with the differentials induce equivalences
on the initial kernel and on each successive kernel modulo the image of the preceding map. -/
theorem LinearMap.nonempty_kerModRange_equiv_of_equiv_comm
    {R : Type u} [CommRing R] {C C' : ℕ → Type u}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, AddCommGroup (C' i)] [∀ i, Module R (C'
      i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (d' : ∀ i, C' i →ₗ[R] C' (i + 1))
    (e : ∀ i, C i ≃ₗ[R] C' i) (he : ∀ i x, e (i + 1) (d i x) = d' i (e i x)) :
    Nonempty (LinearMap.ker (d 0) ≃ₗ[R] LinearMap.ker (d' 0)) ∧
    ∀ i, Nonempty
      ((LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype) ≃ₗ[R]
       (LinearMap.ker (d' (i + 1)) ⧸ (LinearMap.range (d' i)).comap (LinearMap.ker (d' (i +
         1))).subtype)) :=
  let kerEquiv := LinearEquiv.cochainKernelEquiv d d' e he
  ⟨⟨kerEquiv 0⟩, fun i => ⟨Submodule.Quotient.equiv _ _ (kerEquiv (i + 1))
    (LinearEquiv.cochain_map_boundaries d d' e he i)⟩⟩

theorem LinearMap.sum_neg_one_pow_mul_finrank_eq_zero_of_exact
    {k : Type u} [DivisionRing k] (A B C : ℕ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, Module.Finite k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, Module.Finite k (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, Module.Finite k (C i)]
    (f : ∀ i, A i →ₗ[k] B i) (g : ∀ i, B i →ₗ[k] C i) (δ : ∀ i, C i →ₗ[k] A (i + 1))
    (hf0 : Function.Injective (f 0))
    (hfg : ∀ i, Function.Exact (f i) (g i))
    (hgδ : ∀ i, Function.Exact (g i) (δ i))
    (hδf : ∀ i, Function.Exact (δ i) (f (i + 1)))
    (N : ℕ) (hN : Subsingleton (A N)) :
    ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
        ((Module.finrank k (A i) : ℤ) - Module.finrank k (B i) + Module.finrank k (C i)) = 0 := by
  -- The partial Euler sum measures the kernel at the cut.
  have cut (n : ℕ) : (∑ i ∈ Finset.range n, (-1 : ℤ) ^ i *
      ((Module.finrank k (A i) : ℤ) - Module.finrank k (B i) + Module.finrank k (C i))) +
      (-1 : ℤ) ^ n * Module.finrank k (ker (f n)) = 0 := by
    induction n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, ker_eq_bot.mpr hf0, finrank_bot]
      rw [Nat.cast_zero, mul_zero, add_zero]
    | succ n ih =>
      have step : (Module.finrank k (A n) : ℤ) - Module.finrank k (B n) +
          Module.finrank k (C n) =
          Module.finrank k (ker (f n)) + (Module.finrank k (ker (f (n + 1))) : ℤ) := by
        have b := (g n).finrank_range_add_finrank_ker
        have c := (δ n).finrank_range_add_finrank_ker
        rw [(hfg n).linearMap_ker_eq] at b
        rw [(hgδ n).linearMap_ker_eq] at c
        rw [(hδf n).linearMap_ker_eq]
        have a := (f n).finrank_range_add_finrank_ker
        omega
      rw [Finset.sum_range_succ, step, pow_succ, mul_add, ← add_assoc, ih]
      ring
  have h := cut N
  have hz : Module.finrank k (ker (f N)) = 0 := Module.finrank_zero_of_subsingleton
  rw [hz,
    Nat.cast_zero, mul_zero, add_zero] at h
  exact h
