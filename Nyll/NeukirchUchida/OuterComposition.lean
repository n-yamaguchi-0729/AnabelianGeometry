/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Outer

/-!
# Composition of outer isomorphisms

Composition and inversion descend to inner conjugacy classes. The outer map
from base field isomorphisms respects these operations contravariantly.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

section Groups

variable {G H J T : Type*} [Group G] [Group H] [Group J] [Group T]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace T]

/-- Compose two outer isomorphisms, transporting the first conjugator to the target. -/
def outerTrans : Quotient (outerSetoid G H) → Quotient (outerSetoid H J) →
    Quotient (outerSetoid G J) :=
  Quotient.map₂ ContinuousMulEquiv.trans (by
    rintro φ φ' ⟨a, ha⟩ ψ ψ' ⟨b, hb⟩
    refine ⟨b * ψ a, fun g ↦ ?_⟩
    rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply, mul_assoc,
      ← map_mul, ha, map_mul, ← mul_assoc, hb, mul_assoc])

/-- Invert an outer isomorphism. -/
def outerSymm : Quotient (outerSetoid G H) → Quotient (outerSetoid H G) :=
  Quotient.map ContinuousMulEquiv.symm (by
    rintro φ ψ ⟨a, ha⟩
    refine ⟨ψ.symm a⁻¹, fun g ↦ ?_⟩
    apply ψ.injective
    have h := ha (φ.symm g)
    rw [φ.apply_symm_apply] at h
    rw [map_mul, ψ.apply_symm_apply, map_mul, ψ.apply_symm_apply, ψ.apply_symm_apply,
      inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right])

variable (φ : Quotient (outerSetoid G H))

theorem outerTrans_assoc (ψ : Quotient (outerSetoid H J)) (χ : Quotient (outerSetoid J T)) :
    outerTrans (outerTrans φ ψ) χ = outerTrans φ (outerTrans ψ χ) := by
  obtain ⟨f⟩ := φ
  obtain ⟨g⟩ := ψ
  obtain ⟨h⟩ := χ
  rfl

@[simp]
theorem outerTrans_refl :
    outerTrans φ (Quotient.mk _ (ContinuousMulEquiv.refl H)) = φ := by
  obtain ⟨f⟩ := φ
  rfl

@[simp]
theorem refl_outerTrans :
    outerTrans (Quotient.mk _ (ContinuousMulEquiv.refl G)) φ = φ := by
  obtain ⟨f⟩ := φ
  rfl

@[simp]
theorem outerTrans_outerSymm :
    outerTrans φ (outerSymm φ) = Quotient.mk _ (ContinuousMulEquiv.refl G) := by
  obtain ⟨f⟩ := φ
  exact congrArg (Quotient.mk _) f.self_trans_symm

@[simp]
theorem outerSymm_outerTrans :
    outerTrans (outerSymm φ) φ = Quotient.mk _ (ContinuousMulEquiv.refl H) := by
  obtain ⟨f⟩ := φ
  exact congrArg (Quotient.mk _) f.symm_trans_self

end Groups

variable {K L M : Type*} (A B C : Type*) [Field K] [Field L] [Field M]
    [Field A] [Field B] [Field C] [Algebra K A] [Algebra L B] [Algebra M C]
    [CharZero K] [CharZero L] [CharZero M] [IsSepClosure K A] [IsSepClosure L B]
    [IsSepClosure M C]

@[simp]
theorem toOuter_refl :
    toOuter A A (RingEquiv.refl K) = Quotient.mk _ (ContinuousMulEquiv.refl Gal(A/K)) := by
  rw [toOuter_eq _ (RingEquiv.refl A) (fun _ ↦ rfl), conjugation_refl]

/-- Inverting a base isomorphism inverts its outer class. -/
theorem toOuter_symm (τ : L ≃+* K) :
    toOuter B A τ.symm = outerSymm (toOuter A B τ) := by
  let e := IsAlgClosure.equivOfEquiv B A τ
  have he := IsAlgClosure.equivOfEquiv_algebraMap B A τ
  exact (toOuter_eq τ.symm e.symm (symm_over τ e he)).trans
    (congrArg (Quotient.mk _) (conjugation_symm τ e he).symm)

/-- Composition of base isomorphisms becomes reversed composition of outer classes. -/
theorem toOuter_trans (τ : L ≃+* K) (σ : M ≃+* L) :
    toOuter A C (σ.trans τ) = outerTrans (toOuter A B τ) (toOuter B C σ) := by
  let e := IsAlgClosure.equivOfEquiv B A τ
  let f := IsAlgClosure.equivOfEquiv C B σ
  have he := IsAlgClosure.equivOfEquiv_algebraMap B A τ
  have hf := IsAlgClosure.equivOfEquiv_algebraMap C B σ
  exact (toOuter_eq (σ.trans τ) (f.trans e) (fun x ↦ by
    simp only [RingEquiv.trans_apply, e, f, hf, he])).trans
      (congrArg (Quotient.mk _) (conjugation_trans τ e he σ f hf).symm)

end Nyll.NeukirchUchida
