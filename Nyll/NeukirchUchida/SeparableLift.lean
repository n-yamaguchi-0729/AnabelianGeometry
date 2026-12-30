/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Outer
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable

/-! # Lifting base isomorphisms to separable closures in arbitrary characteristic -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Separable

variable {K L : Type*} (A B : Type*) [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsSepClosure K A] [IsSepClosure L B]

/-- Transport the separable closure along an isomorphism, with no
perfectness assumption on the base fields. -/
theorem exists_lift (τ : L ≃+* K) :
    ∃ e : B ≃+* A, ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x) := by
  let := ((algebraMap K A).comp τ.toRingHom).toAlgebra
  have ht : (algebraMap L A).comp τ.symm.toRingHom =
      (RingEquiv.refl A).toRingHom.comp (algebraMap K A) := by
    ext x
    change algebraMap K A (τ (τ.symm x)) = algebraMap K A x
    rw [τ.apply_symm_apply]
  have : Algebra.IsSeparable K A := IsSepClosure.separable
  have : IsSepClosure L A := ⟨IsSepClosure.sep_closed K, ⟨fun x ↦
    IsSeparable.of_equiv_equiv τ.symm (RingEquiv.refl A) ht
      (Algebra.IsSeparable.isSeparable K x)⟩⟩
  exact ⟨(IsSepClosure.equiv L B A).toRingEquiv, (IsSepClosure.equiv L B A).commutes⟩

/-- The outer isomorphism induced by a field isomorphism using separable
closures. This also covers imperfect fields. -/
def toOuter (τ : L ≃+* K) : Quotient (outerSetoid Gal(A/K) Gal(B/L)) :=
  Quotient.mk _ (conjugation τ (exists_lift A B τ).choose (exists_lift A B τ).choose_spec)

variable {A B}

/-- Every lift computes the same outer class. -/
theorem toOuter_eq (τ : L ≃+* K) (e : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    toOuter A B τ = Quotient.mk (outerSetoid _ _) (conjugation τ e he) :=
  lift_independent τ _ _ (exists_lift A B τ).choose_spec he

/-- A representative of this outer class is realized by a lift of the
specified base field isomorphism. -/
theorem toOuter_eq_iff (τ : L ≃+* K) (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    toOuter A B τ = Quotient.mk (outerSetoid _ _) φ ↔
      ∃ e : B ≃+* A, (∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) ∧
        ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)) := by
  constructor
  · obtain ⟨f, hf⟩ := exists_lift A B τ
    intro h
    rw [toOuter_eq τ f hf] at h
    obtain ⟨a, ha⟩ := Quotient.exact h
    refine ⟨a.symm.toRingEquiv.trans f, fun x ↦ ?_, fun g b ↦ ?_⟩
    · change f (a.symm (algebraMap L B x)) = _
      rw [a.symm.commutes, hf]
    have h' : a (f.symm (g (f (a.symm b)))) = φ g (a (a.symm b)) :=
      DFunLike.congr_fun (ha g) (a.symm b)
    rw [a.apply_symm_apply] at h'
    exact h'.symm
  rintro ⟨e, he, hφ⟩
  rw [toOuter_eq τ e he]
  exact congrArg (Quotient.mk _) (ContinuousMulEquiv.ext fun g ↦ AlgEquiv.ext
    fun x ↦ (hφ g x).symm)

end Nyll.NeukirchUchida.Separable
