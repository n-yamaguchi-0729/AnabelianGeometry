/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitSquare
public import Nyll.NeukirchUchida.Local.Transport
public import Nyll.NeukirchUchida.ConjugateSquare

/-! # Filtered reciprocity in arbitrary separable closures -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

open GaloisLevel

variable {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsSepClosure K A] [IsSepClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- The same unit map works simultaneously for all pairs of compatible
actions. The closure models do not need to be the standard ones. -/
theorem FiniteUpper.exists_units (h : FiniteUpper φ) :
    ∃ θ : 𝒪[K]ˣ ≃* 𝒪[L]ˣ,
      (∀ (n : ℕ) (x : 𝒪[K]ˣ), x ∈ principalUnits K n ↔ θ x ∈ principalUnits L n) ∧
      ∀ (a : K ≃+* K) (e : A ≃+* A) (b : L ≃+* L) (f : B ≃+* B)
        (he : ∀ x, e (algebraMap K A x) = algebraMap K A (a x))
        (hf : ∀ x, f (algebraMap L B x) = algebraMap L B (b x)),
        (∀ g, φ (conjugation a e he g) = conjugation b f hf (φ g)) →
        ∀ x y : 𝒪[K]ˣ, ((y : 𝒪[K]) : K) = a.symm x →
          ((θ y : 𝒪[L]) : L) = b.symm (θ x) := by
  let i := IsSepClosure.equiv K A (SeparableClosure K)
  let j := IsSepClosure.equiv L B (SeparableClosure L)
  have hi : FiniteUpper (changeModel i) :=
    finiteUpper_of_realization i.toRingEquiv (fun _ _ ↦ rfl)
  have hj : FiniteUpper (changeModel j) :=
    finiteUpper_of_realization j.toRingEquiv (fun _ _ ↦ rfl)
  have h' := finiteUpper_iff.mp (hi.trans (h.trans hj.symm))
  refine ⟨h'.unitEquiv, h'.unitEquiv_principal, ?_⟩
  intro a e b f he hf hc
  obtain ⟨u, v, hu, hv, hs⟩ := changeModel_square i a e j b f he hf φ hc
  exact h'.unitEquiv_conjugation a b u v hu hv hs

end Nyll.NeukirchUchida.Local
