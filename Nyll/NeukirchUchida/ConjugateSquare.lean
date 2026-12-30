/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Conjugation

/-! # Transport of a semilinear action between choices of closure -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.GaloisLevel

variable {K A S : Type*} [Field K] [Field A] [Field S]
    [Algebra K A] [Algebra K S]
    (i : A ≃ₐ[K] S) (a : K ≃+* K) (e : A ≃+* A)
    (he : ∀ x, e (algebraMap K A x) = algebraMap K A (a x))

/-- An algebra isomorphism identifies the corresponding topological groups. -/
def changeModel (i : A ≃ₐ[K] S) : Gal(S/K) ≃ₜ* Gal(A/K) :=
  conjugation (RingEquiv.refl K) i.toRingEquiv i.commutes

/-- Transport a lift of a base automorphism, respecting conjugation on
both Galois groups. -/
theorem changeModel_lift (he : ∀ x, e (algebraMap K A x) = algebraMap K A (a x)) :
    ∃ (u : S ≃+* S) (hu : ∀ x, u (algebraMap K S x) = algebraMap K S (a x)),
      ∀ g, changeModel i (conjugation a u hu g) =
        conjugation a e he (changeModel i g) := by
  let u := i.symm.toRingEquiv.trans (e.trans i.toRingEquiv)
  have hu : ∀ x, u (algebraMap K S x) = algebraMap K S (a x) := by
    intro x
    change i (e (i.symm (algebraMap K S x))) = _
    rw [i.symm.commutes, he, i.commutes]
  refine ⟨u, hu, fun g ↦ AlgEquiv.ext fun x ↦ ?_⟩
  change i.symm (i (e.symm (i.symm (g (i (e (i.symm (i x)))))))) =
    e.symm (i.symm (g (i (e x))))
  rw [i.symm_apply_apply, i.symm_apply_apply]

variable {L B T : Type*} [Field L] [Field B] [Field T]
    [Algebra L B] [Algebra L T] (j : B ≃ₐ[L] T) (b : L ≃+* L) (f : B ≃+* B)

/-- A commuting square can be checked in the original model. -/
theorem changeModel_square (he : ∀ x, e (algebraMap K A x) = algebraMap K A (a x))
    (hf : ∀ x, f (algebraMap L B x) = algebraMap L B (b x))
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (hc : ∀ g, φ (conjugation a e he g) = conjugation b f hf (φ g)) :
    ∃ (u : S ≃+* S) (v : T ≃+* T)
      (hu : ∀ x, u (algebraMap K S x) = algebraMap K S (a x))
      (hv : ∀ x, v (algebraMap L T x) = algebraMap L T (b x)),
      let ψ := (changeModel i).trans (φ.trans (changeModel j).symm)
      ∀ g, ψ (conjugation a u hu g) = conjugation b v hv (ψ g) := by
  obtain ⟨u, hu, ha⟩ := changeModel_lift i a e he
  obtain ⟨v, hv, hb⟩ := changeModel_lift j b f hf
  refine ⟨u, v, hu, hv, ?_⟩
  intro ψ g
  apply (changeModel j).injective
  rw [hb]
  change changeModel j ((changeModel j).symm (φ (changeModel i _))) =
    conjugation b f hf (changeModel j ((changeModel j).symm (φ (changeModel i g))))
  rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply, ha, hc]

end Nyll.NeukirchUchida.GaloisLevel
