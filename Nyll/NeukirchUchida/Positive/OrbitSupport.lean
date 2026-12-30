/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ProjectedSpecialization

/-! # Uniform orbit support before selecting a place or a conjugate family -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisCohomology

universe u v w

variable (Ω : Type*) [Field Ω] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω]
    [IsAlgClosure (ZMod p) Ω] {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

open scoped Classical in
/-- The same finite set of orbits and the same representative in each
orbit work for every specialization, including those of larger degree. -/
theorem exists_orbit_support (a : ℕ → M) :
    ∃ S : Set (Ω ≃+* Ω), S.Finite ∧ ∀ e : Ω ≃+* Ω,
      ∃ (D : ℕ) (b : M), D ≠ 0 ∧ (b ≠ 0 → ∃ s ∈ S, SameFrobeniusOrbit p s e) ∧
      ∀ {R : Type u} {E : Type v} {ι : Type w} [Field R] [Field E] [Fintype ι]
        [Algebra R E] [Algebra (ZMod p) R] [Algebra (ZMod p) E]
        [Algebra.EssFiniteType (ZMod p) R]
        (v : M →ₗ[ℤ] Additive Rˣ) (y : ι → Eˣ) (g : ι → Ω ≃+* Ω)
        (m : ℕ) (r : ι → ℕ),
        (∀ i, SameFrobeniusOrbit p (g i) e → ∀ x, g i x ^ p ^ m = e x ^ p ^ r i) →
        (∀ n : ℕ, p.Coprime n → ∀ u : ι → ℕ,
          (∀ i, ∀ z : Ω, z ^ n = 1 → g i z = z ^ u i) →
          ∃ z ∈ perfectClosure R E,
            (∏ i, (y i : E) ^ u i) / algebraMap R E ((v (a n)).toMul : R) = z ^ n) →
        IsAlgebraic (ZMod p)
          (algebraMap R E ((v b).toMul : R) ^ p ^ m /
            (∏ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (g i) e),
              (y i : E) ^ p ^ r i) ^ D) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (ZMod p)
  obtain ⟨S, hS, he⟩ := exists_supported_tests.{w} Ω p a
  refine ⟨S, hS, fun e ↦ ?_⟩
  obtain ⟨D, b, hD, hb, ht⟩ := he e
  refine ⟨D, b, hD, hb, ?_⟩
  intro R E ι _ _ _ _ _ _ _ v y g m r hr hs
  exact projected_specialization a b D v y g e m r hs (ht g m r hr)

end Nyll.NeukirchUchida.Positive
