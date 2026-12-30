/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Transport of classes along a commuting family of linear equivalences

An image equality can be checked on the original module. For boundaries
this reduces to lifting a single primitive through a surjective map.
-/

@[expose] public noncomputable section

namespace LinearEquiv

universe u v w

private theorem map_of_membership {R : Type u} [CommRing R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M ≃ₗ[R] N) (A : Submodule R M) (B : Submodule R N)
    (test : ∀ x, x ∈ A ↔ f x ∈ B) : A.map f.toLinearMap = B := by
  refine Submodule.ext fun y => ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (test x).mp hx
  · intro hy
    obtain ⟨x, rfl⟩ := f.surjective y
    exact ⟨x, (test x).mpr hy, rfl⟩

variable {R : Type u} [CommRing R] {C : ℕ → Type v} {D : ℕ → Type w}
  [∀ q, AddCommGroup (C q)] [∀ q, Module R (C q)]
  [∀ q, AddCommGroup (D q)] [∀ q, Module R (D q)]
  (dC : ∀ q, C q →ₗ[R] C (q + 1)) (dD : ∀ q, D q →ₗ[R] D (q + 1))
  (e : ∀ q, C q ≃ₗ[R] D q)
  (he : ∀ q x, e (q + 1) (dC q x) = dD q (e q x))

include he in
theorem cochain_map_ker (q : ℕ) :
    (LinearMap.ker (dC q)).map (e q).toLinearMap = LinearMap.ker (dD q) := by
  refine map_of_membership (e q) _ _ fun x => ?_
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← he]
  exact ⟨fun hz => (congrArg (e (q + 1)) hz).trans (map_zero _),
    fun hz => (e (q + 1)).injective (hz.trans (map_zero _).symm)⟩

/-- Identify cycles by restricting the original equivalence. -/
def cochainKernelEquiv (q : ℕ) : LinearMap.ker (dC q) ≃ₗ[R] LinearMap.ker (dD q) :=
  (e q).ofSubmodules _ _ (cochain_map_ker dC dD e he q)

include he in
theorem cochain_boundary_iff (q : ℕ) (x : C (q + 1)) :
    x ∈ LinearMap.range (dC q) ↔ e (q + 1) x ∈ LinearMap.range (dD q) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e q y, (he q y).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (e q).surjective z
    exact ⟨y, (e (q + 1)).injective ((he q y).trans hz)⟩

include he in
theorem cochain_map_boundaries (q : ℕ) :
    ((LinearMap.range (dC q)).comap (LinearMap.ker (dC (q + 1))).subtype).map
        (cochainKernelEquiv dC dD e he (q + 1)).toLinearMap =
      (LinearMap.range (dD q)).comap (LinearMap.ker (dD (q + 1))).subtype :=
  map_of_membership (cochainKernelEquiv dC dD e he (q + 1)) _ _ fun z =>
    cochain_boundary_iff dC dD e he q z.val

/-- Quotient transport needs only the two consecutive commutative squares. -/
def cochainQuotientEquiv (q : ℕ) :
    (LinearMap.ker (dC (q + 1)) ⧸
      (LinearMap.range (dC q)).comap (LinearMap.ker (dC (q + 1))).subtype) ≃ₗ[R]
    (LinearMap.ker (dD (q + 1)) ⧸
      (LinearMap.range (dD q)).comap (LinearMap.ker (dD (q + 1))).subtype) :=
  Submodule.Quotient.equiv _ _ (cochainKernelEquiv dC dD e he (q + 1))
    (cochain_map_boundaries dC dD e he q)

end LinearEquiv
