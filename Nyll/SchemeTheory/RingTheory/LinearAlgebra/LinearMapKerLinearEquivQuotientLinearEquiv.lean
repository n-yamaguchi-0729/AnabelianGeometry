/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
import Nyll.SchemeTheory.HomologicalAlgebra.CochainModuleComparison

/-!
# Kernel and quotient equivalences of cochain complexes

The induced equivalences use the concrete cycles and boundaries of the corresponding
quasi-isomorphism of module complexes.
-/

@[expose] public section

open CategoryTheory

universe u v

/-- Recover the linear equivalences from the elementwise quasi-isomorphism criterion. -/
theorem LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_elementwise_quasiIso
    {R : Type u} [CommRing R] {C D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (dC : ∀ n, C n →ₗ[R] C (n + 1)) (dD : ∀ n, D n →ₗ[R] D (n + 1)) (f : ∀ n, C n →ₗ[R] D n)
    (hf : ∀ (n : ℕ) (x : C n), f (n + 1) (dC n x) = dD n (f n x))
    (hdC : ∀ (n : ℕ) (x : C n), dC (n + 1) (dC n x) = 0)
    (hdD : ∀ (n : ℕ) (x : D n), dD (n + 1) (dD n x) = 0)
    (h0inj : ∀ x : C 0, dC 0 x = 0 → f 0 x = 0 → x = 0)
    (h0surj : ∀ y : D 0, dD 0 y = 0 → ∃ x : C 0, dC 0 x = 0 ∧ f 0 x = y)
    (hinj : ∀ (i : ℕ) (x : C (i + 1)), dC (i + 1) x = 0 →
      f (i + 1) x ∈ LinearMap.range (dD i) → x ∈ LinearMap.range (dC i))
    (hsurj : ∀ (i : ℕ) (y : D (i + 1)), dD (i + 1) y = 0 →
      ∃ x : C (i + 1), dC (i + 1) x = 0 ∧ f (i + 1) x - y ∈ LinearMap.range (dD i)) :
    (∃ e : LinearMap.ker (dC 0) ≃ₗ[R] LinearMap.ker (dD 0), ∀ x : LinearMap.ker (dC 0), (e x : D
      0) = f 0 x) ∧
    ∀ n : ℕ, ∃ e : (LinearMap.ker (dC (n + 1)) ⧸
        (LinearMap.range (dC n)).comap (LinearMap.ker (dC (n + 1))).subtype) ≃ₗ[R]
      (LinearMap.ker (dD (n + 1)) ⧸ (LinearMap.range (dD n)).comap (LinearMap.ker (dD (n +
        1))).subtype),
      ∀ (x : LinearMap.ker (dC (n + 1))) (y : LinearMap.ker (dD (n + 1))), (y : D (n + 1)) = f (n
        + 1) x →
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  let K : CochainComplex (ModuleCat.{v} R) ℕ :=
    CochainComplex.of (fun i ↦ ModuleCat.of R (C i)) (fun i ↦ ModuleCat.ofHom (dC i))
      (fun i ↦ ModuleCat.hom_ext (LinearMap.ext (hdC i)))
  let L : CochainComplex (ModuleCat.{v} R) ℕ :=
    CochainComplex.of (fun i ↦ ModuleCat.of R (D i)) (fun i ↦ ModuleCat.ofHom (dD i))
      (fun i ↦ ModuleCat.hom_ext (LinearMap.ext (hdD i)))
  have hK (i : ℕ) : K.d i (i + 1) = ModuleCat.ofHom (dC i) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of R (C n)) (fun n ↦ ModuleCat.ofHom (dC n)) i
  have hL (i : ℕ) : L.d i (i + 1) = ModuleCat.ofHom (dD i) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of R (D n)) (fun n ↦ ModuleCat.ofHom (dD n)) i
  let φ : K ⟶ L := CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (f i)) (fun i ↦ by
    rw [hK, hL]
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ hf i x))
  have : QuasiIso φ := (CochainComplex.quasiIso_iff_elementwise φ).mpr (by
    simpa only [hK, hL] using! And.intro h0inj (And.intro h0surj (And.intro hinj hsurj)))
  obtain ⟨h₀, h⟩ := CochainComplex.exists_kernel_and_quotient_equiv_of_quasiIso φ
  constructor
  · erw [hK 0, hL 0] at h₀
    exact h₀
  · intro i
    specialize h i
    erw [hK, hK, hL, hL] at h
    exact h

/-- A degreewise surjection with exact kernel identifies cycles in degree zero and
cycles modulo boundaries in positive degrees. -/
theorem LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_surjective_of_forall_exact
    {R : Type u} [CommRing R] {C D : ℕ → Type v}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (dC : ∀ n, C n →ₗ[R] C (n + 1)) (dD : ∀ n, D n →ₗ[R] D (n + 1)) (f : ∀ n, C n →ₗ[R] D n)
    (hf : ∀ (n : ℕ) (x : C n), f (n + 1) (dC n x) = dD n (f n x))
    (hdC : ∀ (n : ℕ) (x : C n), dC (n + 1) (dC n x) = 0)
    (hsurj : ∀ n, Function.Surjective (f n))
    (hex0 : ∀ x : C 0, f 0 x = 0 → dC 0 x = 0 → x = 0)
    (hexS : ∀ (n : ℕ) (x : C (n + 1)), f (n + 1) x = 0 → dC (n + 1) x = 0 →
      ∃ y : C n, f n y = 0 ∧ dC n y = x) :
    (∃ e : LinearMap.ker (dC 0) ≃ₗ[R] LinearMap.ker (dD 0), ∀ x : LinearMap.ker (dC 0), (e x : D
      0) = f 0 x) ∧
    ∀ n : ℕ, ∃ e : (LinearMap.ker (dC (n + 1)) ⧸
        (LinearMap.range (dC n)).comap (LinearMap.ker (dC (n + 1))).subtype) ≃ₗ[R]
      (LinearMap.ker (dD (n + 1)) ⧸ (LinearMap.range (dD n)).comap (LinearMap.ker (dD (n +
        1))).subtype),
      ∀ (x : LinearMap.ker (dC (n + 1))) (y : LinearMap.ker (dD (n + 1))), (y : D (n + 1)) = f (n
        + 1) x →
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  -- Solve a single lifting problem for both cycles and boundaries.
  have fill (i : ℕ) (b : D i) (z : C (i + 1)) (closed : dC (i + 1) z = 0)
      (compatible : dD i b = f (i + 1) z) :
      ∃ w, f i w = b ∧ dC i w = z := by
    obtain ⟨u, rfl⟩ := hsurj i b
    have kernel : f (i + 1) (z - dC i u) = 0 := by
      rw [map_sub, hf, compatible, sub_self]
    have cycle : dC (i + 1) (z - dC i u) = 0 := by
      rw [map_sub, closed, hdC, sub_zero]
    obtain ⟨v, hv, dv⟩ := hexS i _ kernel cycle
    exact ⟨v + u, by rw [map_add, hv, zero_add], by rw [map_add, dv, sub_add_cancel]⟩
  have lift (i : ℕ) (b : D i) (closed : dD i b = 0) :
      ∃ w, dC i w = 0 ∧ f i w = b := by
    obtain ⟨w, hw, dw⟩ := fill i b 0 (map_zero _) (closed.trans (map_zero _).symm)
    exact ⟨w, dw, hw⟩
  refine LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_elementwise_quasiIso
    dC dD f hf hdC ?_ (fun x dx fx => hex0 x fx dx) (lift 0) ?_ ?_
  · intro i y
    obtain ⟨x, rfl⟩ := hsurj i y
    exact (congrArg (dD (i + 1)) (hf i x).symm).trans
      ((hf (i + 1) (dC i x)).symm.trans ((congrArg (f (i + 2)) (hdC i x)).trans (map_zero _)))
  · rintro i z dz ⟨b, hb⟩
    obtain ⟨w, _, dw⟩ := fill i b z dz hb
    exact ⟨w, dw⟩
  · intro i b closed
    obtain ⟨w, dw, rfl⟩ := lift (i + 1) b closed
    exact ⟨w, dw, 0, (map_zero _).trans (sub_self _).symm⟩
