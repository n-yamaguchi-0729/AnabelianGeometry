/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.MonomialTests
public import Mathlib.LinearAlgebra.Pi

/-! # Simultaneous characters for a family of partially defined tests -/

@[expose] public section

namespace GaloisCohomology

variable (Ω : Type*) [Field Ω] (p : ℕ) {M : Type*} [AddCommGroup M] (a : ℕ → M)

/-- A form on a sequence is tested if its exponents, after multiplication
by a single nonzero integer, agree on all prime-to-characteristic roots
of unity with a product of field automorphisms. -/
def MonomialTest (f : M →ₗ[ℤ] ℤ) : Prop :=
  ∃ (w : Ωˣ →* Ωˣ) (k : ℕ), w ∈ automorphismProducts Ω ∧ k ≠ 0 ∧
    ∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 → ζ ^ ((k : ℤ) * f (a n)) = w ζ

variable [Module.Finite ℤ M]

/-- It suffices to test forms where a character can be computed. In
particular, the common kernel may contain all constant functions. -/
theorem exists_monomial_on_tests :
    ∃ (d r : ℕ) (v : Fin r → M) (g : Fin r → Ω ≃+* Ω), d ≠ 0 ∧
      ∀ f : M →ₗ[ℤ] ℤ, MonomialTest Ω p a f →
      ∀ (n : ℕ), p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
        ζ ^ ((d : ℤ) * f (a n)) = ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i) := by
  let I := {f : M →ₗ[ℤ] ℤ // MonomialTest Ω p a f}
  let q : M →ₗ[ℤ] (I → ℤ) := LinearMap.pi fun f ↦ f.val
  let e (i : I) : q.range →ₗ[ℤ] ℤ := (LinearMap.proj i).comp q.range.subtype
  let a' := q.rangeRestrict ∘ a
  have ht (b : q.range) (hb : b ≠ 0) :
      ∃ (f : q.range →ₗ[ℤ] ℤ) (w : Ωˣ →* Ωˣ) (k : ℕ),
        f b ≠ 0 ∧ w ∈ automorphismProducts Ω ∧ k ≠ 0 ∧
          ∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
            ζ ^ ((k : ℤ) * f (a' n)) = w ζ := by
    have h : ∃ i : I, b.val i ≠ 0 := by
      by_contra! h
      exact hb (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := h
    obtain ⟨w, k, hw, hk, he⟩ := i.property
    exact ⟨e i, w, k, hi, hw, hk, he⟩
  obtain ⟨d, r, v, g, hd, hv⟩ := exists_monomial_of_linear_tests Ω p a' ht
  have hs : Function.Surjective q.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  choose y hy using fun i ↦ hs (v i)
  refine ⟨d, r, y, g, hd, fun f hf n hn ζ hζ ↦ ?_⟩
  have h := hv (e ⟨f, hf⟩) n hn ζ hζ
  simp_rw [← hy] at h
  exact h

end GaloisCohomology
