/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectionGalois
public import Nyll.NeukirchUchida.Positive.Uniqueness
public import Nyll.NeukirchUchida.Outer

/-! # Outer isomorphisms induced by isomorphisms of perfections -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

/-- The outer class determined by an isomorphism of perfections. -/
def toOuter (τ : Q ≃+* P) : Quotient (outerSetoid Gal(A/K) Gal(B/L)) :=
  have := closure_perfection K A
  have := closure_perfection L B
  Quotient.mk _ (transport τ (IsAlgClosure.equivOfEquiv B A τ)
    (IsAlgClosure.equivOfEquiv_algebraMap B A τ))

/-- Any lift computes the same outer class. -/
theorem toOuter_eq (τ : Q ≃+* P) (e : B ≃+* A) (he : ∀ x : Q, e x = (τ x : A)) :
    toOuter τ = Quotient.mk (outerSetoid _ _) (transport τ e he) := by
  have := closure_perfection K A
  have := closure_perfection L B
  let f := IsAlgClosure.equivOfEquiv B A τ
  have hf (x : Q) : f x = (τ x : A) := IsAlgClosure.equivOfEquiv_algebraMap B A τ x
  obtain ⟨a, ha⟩ := Quotient.exact (lift_independent τ f e hf he)
  refine Quotient.sound ⟨a.restrictScalars L, fun g ↦ ?_⟩
  ext x
  exact DFunLike.congr_fun (ha ((perfectionGalois K A).symm g)) x

/-- Equality of outer classes is equivalent to realizing the given representative
by a lift of the specified isomorphism of perfections. -/
theorem toOuter_eq_iff (τ : Q ≃+* P) (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    toOuter τ = Quotient.mk (outerSetoid _ _) φ ↔
      ∃ e : B ≃+* A, (∀ x : Q, e x = (τ x : A)) ∧
        ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b)) := by
  constructor
  · have := closure_perfection K A
    have := closure_perfection L B
    let f := IsAlgClosure.equivOfEquiv B A τ
    have hf (x : Q) : f x = (τ x : A) := IsAlgClosure.equivOfEquiv_algebraMap B A τ x
    intro h
    rw [toOuter_eq τ f hf] at h
    obtain ⟨a, ha⟩ := Quotient.exact h
    refine ⟨a.symm.toRingEquiv.trans f, fun x ↦ ?_, fun g b ↦ ?_⟩
    · change f (a.symm x) = _
      rw [fixes_perfection, hf]
    · have h' : a (f.symm (g (f (a.symm b)))) = φ g (a (a.symm b)) :=
        DFunLike.congr_fun (ha g) (a.symm b)
      rw [a.apply_symm_apply] at h'
      exact h'.symm
  rintro ⟨e, he, hφ⟩
  rw [toOuter_eq τ e he]
  exact congrArg (Quotient.mk _) (ContinuousMulEquiv.ext fun g ↦ AlgEquiv.ext
    fun x ↦ (hφ g x).symm)

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Changing the map of perfections by a Frobenius power preserves its outer class. -/
theorem toOuter_frobenius {τ υ : Q ≃+* P} (h : (frobeniusSetoid p Q P).r τ υ) :
    toOuter τ = toOuter υ := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  have := closure_perfection L B
  let e := IsAlgClosure.equivOfEquiv B A τ
  have he (x : Q) : e x = (τ x : A) := IsAlgClosure.equivOfEquiv_algebraMap B A τ x
  let φ := transport τ e he
  obtain ⟨i, j, hij⟩ := h
  let f := (e.trans (iterateFrobeniusEquiv A p i)).trans (iterateFrobeniusEquiv A p j).symm
  have hf (x : B) : e x ^ p ^ i = f x ^ p ^ j :=
    ((iterateFrobeniusEquiv A p j).apply_symm_apply _).symm
  rw [toOuter_eq τ e he, eq_comm, toOuter_eq_iff]
  refine ⟨f, fun x ↦ ?_, realization_of_frobenius (p := p) (e := e) φ (fun _ _ ↦ rfl)
    ⟨i, j, hf⟩⟩
  apply iterateFrobenius_inj A p j
  rw [iterateFrobenius_def, iterateFrobenius_def, ← hf, he]
  exact congrArg Subtype.val (hij x)

end Nyll.NeukirchUchida.Positive
