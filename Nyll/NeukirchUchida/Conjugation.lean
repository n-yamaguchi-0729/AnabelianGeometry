/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.Topology.GaloisConjugation

/-!
# Contravariant transport of Galois groups

A field isomorphism over a specified base isomorphism acts in the opposite
direction on automorphisms. No finiteness condition is needed for continuity.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida

open RamificationTheory.Field.absoluteGaloisGroup

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    (τ : L ≃+* K) (e : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x))

include he in
/-- The inverse lift lies over the inverse isomorphism. -/
theorem symm_over (x : K) :
    e.symm (algebraMap K A x) = algebraMap L B (τ.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, he, τ.apply_symm_apply]

/-- The homomorphism underlying contravariant conjugation. -/
def conjugationHom (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    Gal(A/K) →* Gal(B/L) where
  toFun g := AlgEquiv.ofCommutes (e := e.trans (g.toRingEquiv.trans e.symm)) fun x ↦ by
    change e.symm (g (e (algebraMap L B x))) = _
    rw [he, g.commutes, ← he, e.symm_apply_apply]
  map_one' := by
    ext x
    exact e.symm_apply_apply x
  map_mul' g h := by
    ext x
    exact congrArg (fun y ↦ e.symm (g y)) (e.apply_symm_apply (h (e x))).symm

/-- Conjugation by a lift of a base isomorphism, with the Krull topologies. -/
def conjugation (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    Gal(A/K) ≃ₜ* Gal(B/L) where
  toFun := conjugationHom τ e he
  invFun := conjugationHom τ.symm e.symm (symm_over τ e he)
  left_inv g := by
    ext x
    change e (e.symm (g (e (e.symm x)))) = g x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  right_inv g := by
    ext x
    change e.symm (e (g (e.symm (e x)))) = g x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  map_mul' := map_mul (conjugationHom τ e he)
  continuous_toFun := semilinear_conjugation_continuous τ.symm e.symm
    (symm_over τ e he) (conjugationHom τ e he) fun _ ↦ rfl
  continuous_invFun := semilinear_conjugation_continuous τ e he
    (conjugationHom τ.symm e.symm (symm_over τ e he)) fun _ ↦ rfl

/-- Pointwise form of the contravariant action. -/
theorem conjugation_apply (g : Gal(A/K)) (x : B) :
    conjugation τ e he g x = e.symm (g (e x)) := rfl

@[simp]
theorem conjugation_refl :
    conjugation (RingEquiv.refl K) (RingEquiv.refl A) (fun _ ↦ rfl) =
      ContinuousMulEquiv.refl Gal(A/K) := by
  ext g x
  rfl

/-- Inverting the lift inverts the continuous group equivalence. -/
theorem conjugation_symm :
    (conjugation τ e he).symm = conjugation τ.symm e.symm (symm_over τ e he) := by
  ext g x
  rfl

/-- Composition reverses the order of the field isomorphisms. -/
theorem conjugation_trans {M C : Type*} [Field M] [Field C] [Algebra M C]
    (σ : M ≃+* L) (f : C ≃+* B)
    (hf : ∀ x : M, f (algebraMap M C x) = algebraMap L B (σ x)) :
    (conjugation τ e he).trans (conjugation σ f hf) =
      conjugation (σ.trans τ) (f.trans e) (fun x ↦ by
        simp only [RingEquiv.trans_apply, hf, he]) := by
  ext g x
  rfl

end Nyll.NeukirchUchida
