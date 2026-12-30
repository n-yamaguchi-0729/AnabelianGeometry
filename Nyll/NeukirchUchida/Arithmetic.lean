/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Conjugation
public import Nyll.NeukirchUchida.Projection

/-!
# Realizing the isomorphism on the base of an arithmetic fundamental group

Surjectivity lets us test the conjugation equation on the total group. This transfers
both existence and uniqueness of a realization to the arithmetic projection square.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

variable {P Q K L A B : Type*} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace P] [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [T2Space Gal(A/K)] [T2Space Gal(B/L)]
    (p : P →ₜ* Gal(A/K)) (q : Q →ₜ* Gal(B/L))
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (φ : P ≃ₜ* Q) (hker : ∀ y, p y = 1 ↔ q (φ y) = 1)

/-- A field isomorphism realizes the descended isomorphism exactly when it intertwines
the actions coming from the two projections. -/
theorem projectionEquiv_realizes_iff (e : B ≃+* A) :
    (∀ (g : Gal(A/K)) (x : B), projectionEquiv p q hp hq φ hker g x = e.symm (g (e x))) ↔
      ∀ (y : P) (x : B), q (φ y) x = e.symm (p y (e x)) := by
  rw [hp.forall]
  simp only [projectionEquiv_apply]

/-- After transport along a lift of a base isomorphism, the arithmetic square commutes
if and only if the lift realizes the descended Galois isomorphism. -/
theorem projection_commutes_iff (τ : L ≃+* K) (e : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    (∀ y, q (φ y) = conjugation τ e he (p y)) ↔
      ∀ (g : Gal(A/K)) (x : B), projectionEquiv p q hp hq φ hker g x = e.symm (g (e x)) := by
  rw [projectionEquiv_realizes_iff]
  exact forall_congr' fun _ ↦ ⟨fun h x ↦ DFunLike.congr_fun h x, fun h ↦ AlgEquiv.ext h⟩

/-- Transfer the pointed closure-transport statement to the projections, including
the condition on the restriction to the base field and uniqueness of the lift. -/
theorem existsUnique_projectionRealization_iff :
    (∃! e : B ≃+* A,
      (∃ τ : L ≃+* K, ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) ∧
      ∀ (g : Gal(A/K)) (x : B), projectionEquiv p q hp hq φ hker g x = e.symm (g (e x))) ↔
    (∃! e : B ≃+* A,
      (∃ τ : L ≃+* K, ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) ∧
      ∀ (y : P) (x : B), q (φ y) x = e.symm (p y (e x))) := by
  exact existsUnique_congr fun e ↦
    and_congr_right' (projectionEquiv_realizes_iff p q hp hq φ hker e)

end Nyll.NeukirchUchida
