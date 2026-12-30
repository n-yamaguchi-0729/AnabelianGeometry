/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Conjugation
public import Nyll.NeukirchUchida.Uniqueness

/-!
# From pointed reconstruction to outer reconstruction

The quotient uses conjugation in the target. Writing the relation as an
intertwining equation avoids choosing an orientation for inner automorphisms.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida

/-- Identify continuous isomorphisms that differ by inner conjugation in the target. -/
def outerSetoid (G H : Type*) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] :
    Setoid (G ≃ₜ* H) where
  r φ ψ := ∃ a : H, ∀ g, a * φ g = ψ g * a
  iseqv := by
    refine ⟨fun φ ↦ ⟨1, by simp only [one_mul, mul_one, implies_true]⟩, ?_, ?_⟩
    · rintro φ ψ ⟨a, ha⟩
      exact ⟨a⁻¹, fun g ↦ by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_inv_cancel_right]⟩
    · rintro φ ψ χ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨b * a, fun g ↦ by rw [mul_assoc, ha, ← mul_assoc, hb, mul_assoc]⟩

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- Pointed reconstruction for the two chosen closures. -/
def Pointed (K L A B : Type*) [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] : Prop :=
  ∀ φ : Gal(A/K) ≃ₜ* Gal(B/L), ∃! e : B ≃+* A,
    (∃ τ : L ≃+* K, ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) ∧
    ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))

/-- Two lifts of the same base map give the same outer class. -/
theorem lift_independent (τ : L ≃+* K) (e f : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x))
    (hf : ∀ x : L, f (algebraMap L B x) = algebraMap K A (τ x)) :
    Quotient.mk (outerSetoid _ _) (conjugation τ e he) =
      Quotient.mk _ (conjugation τ f hf) := by
  refine Quotient.sound ⟨AlgEquiv.ofCommutes (e := e.trans f.symm) ?_, ?_⟩
  · intro x
    rw [RingEquiv.trans_apply, he, ← hf, f.symm_apply_apply]
  · intro g
    ext x
    change f.symm (e (e.symm (g (e x)))) = f.symm (g (f (f.symm (e x))))
    rw [e.apply_symm_apply, f.apply_symm_apply]

variable (A B) [CharZero K] [CharZero L] [IsSepClosure K A] [IsSepClosure L B]

/-- The outer isomorphism induced by a field isomorphism in characteristic zero. -/
def toOuter (τ : L ≃+* K) : Quotient (outerSetoid Gal(A/K) Gal(B/L)) :=
  Quotient.mk _ (conjugation τ (IsAlgClosure.equivOfEquiv B A τ)
    (IsAlgClosure.equivOfEquiv_algebraMap B A τ))

variable {A B}

/-- Compute the outer map with any chosen lift. -/
theorem toOuter_eq (τ : L ≃+* K) (e : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    toOuter A B τ = Quotient.mk _ (conjugation τ e he) :=
  lift_independent τ _ _ (IsAlgClosure.equivOfEquiv_algebraMap B A τ) he

variable [Algebra.EssFiniteType ℚ K]

/-- A finitely generated source suffices to recover the base map from the outer class. -/
theorem toOuter_injective :
    Function.Injective (toOuter (K := K) (L := L) A B) := by
  intro τ σ hτσ
  let e := IsAlgClosure.equivOfEquiv B A τ
  let f := IsAlgClosure.equivOfEquiv B A σ
  have he := IsAlgClosure.equivOfEquiv_algebraMap B A τ
  have hf := IsAlgClosure.equivOfEquiv_algebraMap B A σ
  obtain ⟨a, ha⟩ := Quotient.exact hτσ
  have eq : e = a.toRingEquiv.trans f := by
    apply realization_unique (conjugation τ e he) (fun _ _ ↦ rfl)
    intro g x
    apply a.injective
    exact (DFunLike.congr_fun (ha g) x).trans (a.apply_symm_apply _).symm
  ext x
  apply (algebraMap K A).injective
  rw [← he, ← hf]
  change e _ = f _
  rw [eq, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, a.commutes]

/-- The outer Isom correspondence for any pair satisfying pointed reconstruction. -/
def Pointed.outerEquiv (h : Pointed K L A B) :
    (L ≃+* K) ≃ Quotient (outerSetoid Gal(A/K) Gal(B/L)) := by
  refine Equiv.ofBijective (toOuter A B) ⟨toOuter_injective, ?_⟩
  rintro ⟨φ⟩
  obtain ⟨e, ⟨⟨τ, he⟩, hφ⟩, -⟩ := h φ
  refine ⟨τ, (toOuter_eq τ e he).trans (congrArg (Quotient.mk _) ?_)⟩
  ext g x
  exact (hφ g x).symm

end Nyll.NeukirchUchida
