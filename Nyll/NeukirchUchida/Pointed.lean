/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.FixedField
public import Nyll.NeukirchUchida.Outer

/-!
# Evaluating pointed reconstruction

Once existence and uniqueness hold, the lift and the base map are canonical.
The same formulas apply when the two closures of a single field differ.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Pointed

variable {K L M A B C : Type*} [Field K] [Field L] [Field M] [Field A] [Field B] [Field C]
    [Algebra K A] [Algebra L B] [Algebra M C]
    (h : Pointed K L A B) (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- The unique isomorphism of the chosen closures inducing the given isomorphism. -/
def lift : B ≃+* A := (h φ).exists.choose

/-- Restrict the lift to the base fields. -/
def base : L ≃+* K := (h φ).exists.choose_spec.1.choose

/-- The lift extends the reconstructed base map. -/
@[simp]
theorem lift_algebraMap (x : L) :
    h.lift φ (algebraMap L B x) = algebraMap K A (h.base φ x) :=
  (h φ).exists.choose_spec.1.choose_spec x

/-- The reconstructed lift realizes the specified isomorphism pointwise. -/
theorem apply (g : Gal(A/K)) (x : B) :
    φ g x = (h.lift φ).symm (g (h.lift φ x)) :=
  (h φ).exists.choose_spec.2 g x

/-- The original continuous isomorphism is recovered exactly. -/
@[simp]
theorem conjugation_lift :
    conjugation (h.base φ) (h.lift φ) (h.lift_algebraMap φ) = φ := by
  ext g x
  exact (h.apply φ g x).symm

/-- For Galois extensions one only has to check the pointwise formula. -/
theorem lift_eq [IsGalois K A] [IsGalois L B] {e : B ≃+* A}
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) :
    h.lift φ = e :=
  (h φ).unique (h φ).exists.choose_spec ⟨(existsUnique_baseEquiv φ e he).exists, he⟩

/-- Conjugating by a given lift and reconstructing it are inverse operations. -/
@[simp]
theorem lift_conjugation (τ : L ≃+* K) (e : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    h.lift (conjugation τ e he) = e :=
  (h _).unique (h _).exists.choose_spec ⟨⟨τ, he⟩, fun _ _ ↦ rfl⟩

@[simp]
theorem base_conjugation (τ : L ≃+* K) (e : B ≃+* A)
    (he : ∀ x : L, e (algebraMap L B x) = algebraMap K A (τ x)) :
    h.base (conjugation τ e he) = τ := by
  ext x
  apply (algebraMap K A).injective
  rw [← lift_algebraMap, lift_conjugation, he]

@[simp]
theorem lift_refl (h₀ : Pointed K K A A) :
    h₀.lift (ContinuousMulEquiv.refl Gal(A/K)) = RingEquiv.refl A :=
  h₀.lift_conjugation (.refl K) (.refl A) (fun _ ↦ rfl)

theorem lift_symm (h' : Pointed L K B A) :
    h'.lift φ.symm = (h.lift φ).symm := by
  conv_lhs => rw [← h.conjugation_lift φ, conjugation_symm, lift_conjugation]

variable (h' : Pointed L M B C) (h'' : Pointed K M A C) (ψ : Gal(B/L) ≃ₜ* Gal(C/M))

/-- Reconstruction reverses the order of composition. -/
theorem lift_trans :
    h''.lift (φ.trans ψ) = (h'.lift ψ).trans (h.lift φ) := by
  conv_lhs =>
    rw [← h.conjugation_lift φ, ← h'.conjugation_lift ψ, conjugation_trans, lift_conjugation]

/-- The base map is also contravariant. -/
theorem base_trans :
    h''.base (φ.trans ψ) = (h'.base ψ).trans (h.base φ) := by
  conv_lhs =>
    rw [← h.conjugation_lift φ, ← h'.conjugation_lift ψ, conjugation_trans, base_conjugation]

end Nyll.NeukirchUchida.Pointed
