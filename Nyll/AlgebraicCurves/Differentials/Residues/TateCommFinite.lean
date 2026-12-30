/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.TateTrace

/-! # Finite rank of the compressed commutator

The complementary projection kills the integral lattice. On a pole window
it therefore factors through the finite quotient by that lattice.
The two products in the commutator can then be estimated directly inside
the range of the projection.
-/

@[expose] public section

open AlgebraicCurve AlgebraicCurve.Place.CompletionQuotients

namespace ModularCurve.KwF4gRRTate

section Projection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Only the two maps from the range into the complementary part need finite rank. -/
theorem finite_compression {p f g : V →ₗ[K] V} (comm : f ∘ₗ g = g ∘ₗ f)
    {A : Submodule K V} (inside : LinearMap.range p ≤ A)
    (hf : FiniteDimensional K (LinearMap.range ((LinearMap.id - p) ∘ₗ f ∘ₗ A.subtype)))
    (hg : FiniteDimensional K (LinearMap.range ((LinearMap.id - p) ∘ₗ g ∘ₗ A.subtype))) :
    FiniteDimensional K (LinearMap.range (tateCommRestrict p f g)) := by
  let parts (a b : V →ₗ[K] V) :=
    (LinearMap.range ((LinearMap.id - p) ∘ₗ a ∘ₗ A.subtype)).map (p.rangeRestrict ∘ₗ b)
  have left : FiniteDimensional K (parts f g) := Module.Finite.map _ _
  have right : FiniteDimensional K (parts g f) := Module.Finite.map _ _
  have := Submodule.finiteDimensional_sup (parts f g) (parts g f)
  refine Submodule.finiteDimensional_of_le (S₂ := parts f g ⊔ parts g f) ?_
  rintro _ ⟨x, rfl⟩
  let a : A := ⟨x, inside x.property⟩
  have term (r s : V →ₗ[K] V) : p.rangeRestrict (s (r x - p (r x))) ∈ parts r s :=
    ⟨_, LinearMap.mem_range_self ((LinearMap.id - p) ∘ₗ r ∘ₗ A.subtype) a, rfl⟩
  refine Submodule.mem_sup.mpr ⟨_, term f g, _, neg_mem (term g f), ?_⟩
  exact Subtype.ext ((sub_eq_add_neg _ _).symm.trans (tateComm_eq_of_commute comm x).symm)

end Projection

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem ker_tateProj_inf_integers :
    LinearMap.ker (tateProj u) ⊓ adicIntegersKSubmod u = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ h =>
    (tateProj_of_mem u h.2).symm.trans (LinearMap.mem_ker.mp h.1)

theorem finite_window_projection [u.FiniteResidue]
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K ((poleWindowKSubmod u πh M).map (LinearMap.id - tateProj u)) := by
  have := poleWindowFinite u πh hπh M
  apply finite_image_modulo (adicIntegersKSubmod u)
  exact fun x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (tateProj_of_mem u hx).symm)

theorem finiteDimensional_ker_inf_poleWindow [u.FiniteResidue]
    (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K
      ((LinearMap.ker (tateProj u) ⊓ poleWindowKSubmod u πh M : Submodule K _)) := by
  have := finite_window_projection u πh hπh M
  refine Submodule.finiteDimensional_of_le
    (S₂ := (poleWindowKSubmod u πh M).map (LinearMap.id - tateProj u)) ?_
  intro x hx
  refine ⟨x, hx.2, ?_⟩
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mem_ker.mp hx.1, sub_zero]

theorem finiteDimensional_principalPart_range [u.FiniteResidue] (fh : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range
      ((LinearMap.id - tateProj u) ∘ₗ lmulK u fh ∘ₗ (adicIntegersKSubmod u).subtype)) := by
  obtain ⟨π, prime⟩ := IsDiscreteValuationRing.exists_irreducible u.adicCompletionIntegers
  obtain ⟨m, integral⟩ := clearPole u π prime fh
  have := finite_window_projection u π prime m
  rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  exact Submodule.finiteDimensional_of_le
    (Submodule.map_mono (f := LinearMap.id - tateProj u)
      (lmul_adicIntegers_subset_poleWindow u fh π m integral))

theorem finite_comm_at [u.FiniteResidue] (f g : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range
      (tateCommRestrict (tateProj u) (lmulK u f) (lmulK u g))) :=
  finite_compression (p := tateProj u) (f := lmulK u f) (g := lmulK u g)
    (LinearMap.ext fun x => mul_left_comm f g x)
    (range_tateProj u).le (finiteDimensional_principalPart_range u f)
      (finiteDimensional_principalPart_range u g)

end ModularCurve.KwF4gRRTate

theorem AlgebraicCurve.tateCommFinite {K L : Type*} [Field K] [Field L] [Algebra K L]
    [∀ u : AlgebraicCurve.Place K L, u.FiniteResidue] :
    ModularCurve.KwF4gRRTate.KwF4gRRTateCommFinite K L :=
  fun u => ModularCurve.KwF4gRRTate.finite_comm_at u
