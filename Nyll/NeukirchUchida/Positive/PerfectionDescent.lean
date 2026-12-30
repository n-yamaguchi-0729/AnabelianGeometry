/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Isom
public import Nyll.NeukirchUchida.AlgebraicOuter

/-! # Descent from the perfection to the original field -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

include k in
/-- The outer isomorphism induced by an isomorphism of perfections comes
from a specified field isomorphism precisely when the two agree on the
original field up to an integral Frobenius power. -/
theorem toOuter_eq_original_iff (τ : Q ≃+* P) (σ : L ≃+* K) (f : B ≃+* A)
    (hf : ∀ x : L, f (algebraMap L B x) = algebraMap K A (σ x)) :
    toOuter τ = Quotient.mk (outerSetoid _ _) (conjugation σ f hf) ↔
      ∃ i j : ℕ, ∀ x : L, τ (algebraMap L Q x) ^ p ^ i = algebraMap K P (σ x) ^ p ^ j := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  constructor
  · intro h
    obtain ⟨e, he, hφ⟩ := (toOuter_eq_iff τ (conjugation σ f hf)).mp h
    obtain ⟨i, j, hij⟩ := (realization_iff_frobenius (k := k) (p := p) (f := f)
      (conjugation σ f hf) hφ).mp (fun _ _ ↦ rfl)
    refine ⟨i, j, fun x ↦ Subtype.ext ?_⟩
    change (τ (algebraMap L Q x) : A) ^ p ^ i = algebraMap K A (σ x) ^ p ^ j
    rw [← he, ← hf]
    exact hij (algebraMap L B x)
  rintro ⟨i, j, h⟩
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  have := closure_perfection L B
  let e := IsAlgClosure.equivOfEquiv B A τ
  have he (x : Q) : e x = (τ x : A) := IsAlgClosure.equivOfEquiv_algebraMap B A τ x
  let g := (e.trans (iterateFrobeniusEquiv A p i)).trans (iterateFrobeniusEquiv A p j).symm
  have hg (x : B) : e x ^ p ^ i = g x ^ p ^ j :=
    ((iterateFrobeniusEquiv A p j).apply_symm_apply _).symm
  have hb (x : L) : g (algebraMap L B x) = algebraMap K A (σ x) := by
    apply iterateFrobenius_inj A p j
    rw [iterateFrobenius_def, iterateFrobenius_def, ← hg]
    change e (algebraMap L Q x : Q) ^ p ^ i = _
    rw [he]
    exact congrArg Subtype.val (h x)
  rw [← lift_independent σ g f hb hf, toOuter_eq_iff]
  exact ⟨e, he, realization_of_frobenius (p := p) (e := g) (f := e)
    (conjugation σ g hb) (fun _ _ ↦ rfl) ⟨j, i, fun x ↦ (hg x).symm⟩⟩

include k in
/-- When the pointed theorem holds over the original fields, each map
of their perfections recovers a unique isomorphism of the original fields. -/
theorem existsUnique_original (h : Pointed K L A B) (τ : Q ≃+* P) :
    ∃! σ : L ≃+* K, ∃ i j : ℕ, ∀ x : L,
      τ (algebraMap L Q x) ^ p ^ i = algebraMap K P (σ x) ^ p ^ j := by
  have test (σ : L ≃+* K) : toOuter τ = h.algebraicOuterEquiv σ ↔
      ∃ i j : ℕ, ∀ x : L, τ (algebraMap L Q x) ^ p ^ i = algebraMap K P (σ x) ^ p ^ j :=
    toOuter_eq_original_iff (k := k) p τ σ (IsAlgClosure.equivOfEquiv B A σ)
      (IsAlgClosure.equivOfEquiv_algebraMap B A σ)
  obtain ⟨σ, hσ⟩ := h.algebraicOuterEquiv.surjective (toOuter τ)
  exact ⟨σ, (test σ).mp hσ.symm, fun υ hυ ↦
    h.algebraicOuterEquiv.injective (((test υ).mpr hυ).symm.trans hσ.symm)⟩

end Nyll.NeukirchUchida.Positive
