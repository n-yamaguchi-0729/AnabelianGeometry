/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.FiniteStage

/-!
# Local restriction in the separable closure models

For each prime above a finite place, realize the intersection with the
decomposition subgroup as the local absolute Galois group. The restriction
tests for two-coboundaries then agree.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField IsDedekindDomain IntermediateField MulAction Detection
open scoped Pointwise

attribute [local instance] numberField_fixedField isAlgClosure_fixedField

private lemma boundary_on_subgroup {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (D : Subgroup H) (e : G ≃ₜ* D)
    (f : G → H) (hf : ∀ x, f x = (e x).val) {p : ℕ} (c : H → H → ZMod p) :
    (¬ Boundary (fun x y : D ↦ c x y)) ↔ ¬ Boundary (fun x y ↦ c (f x) (f y)) := by
  rw [boundary_iff_pull e]
  simp only [hf]

variable {A : Type*} [Field A] [CharZero A] [IsAlgClosure ℚ A]
    (U : OpenSubgroup Gal(A/ℚ)) (P : Ideal (𝓞 A))

local notation "K" => fixedField U.toSubgroup
local notation "D" => U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P


local notation "S" => SeparableClosure K

variable (v : HeightOneSpectrum (𝓞 (fixedField U.toSubgroup)))

local notation "F" => v.adicCompletion K

/-- Realize the intersection as the local group with its action on the
chosen separable closures. -/
theorem exists_local_stage_equiv [P.IsPrime] (hp : P.under (𝓞 K) = v.asIdeal)
    (T : Type*) [Field T] [Algebra F T] [IsAlgClosure F T] :
    ∃ (j : S →+* T) (r : Gal(T/F) →ₜ* Gal(S/K)) (e : Gal(T/F) ≃ₜ* ↥D),
      (∀ x : K, j (algebraMap K S x) = algebraMap F T (algebraMap K F x)) ∧
      (∀ σ x, j (r σ x) = σ (j x)) ∧
      ∀ σ, (finiteStageEquiv U (r σ)).val = (e σ).val := by
  obtain ⟨j, e, hj, he⟩ := exists_local_equiv v P hp T
  let a := stageClosureEquiv U
  let b := conjugation (RingEquiv.refl K) a.toRingEquiv a.commutes
  let r : Gal(T/F) →ₜ* Gal(S/K) :=
    ⟨b.toMonoidHom.comp ((stabilizer Gal(A/K) P).subtype.comp e.toMonoidHom),
      b.continuous.comp (continuous_subtypeVal.comp e.continuous)⟩
  refine ⟨j.comp a.toRingHom, r, e.trans (fixedFieldStabilizerEquiv U P), ?_, ?_, ?_⟩
  · intro x
    change j (a (algebraMap K S x)) = _
    rw [a.commutes, hj]
  · intro σ x
    change j (a (a.symm ((e σ).val (a x)))) = σ (j (a x))
    rw [a.apply_symm_apply, he]
  intro σ
  exact congrArg (fun x ↦ (fixedFieldEquivOpen U x).val) (b.symm_apply_apply (e σ).val)

local notation "T" => SeparableClosure F

/-- The local coboundary test can be carried out on the separable closures
of the number field and the completion. -/
theorem exists_local_transport [P.IsPrime] (hp : P.under (𝓞 K) = v.asIdeal)
    {p : ℕ} (c : Gal(A/ℚ) → Gal(A/ℚ) → ZMod p) :
    ∃ (j : S →+* T) (r : Gal(T/F) →ₜ* Gal(S/K)),
      (∀ x : K, j (algebraMap K S x) = algebraMap F T (algebraMap K F x)) ∧
      (∀ σ x, j (r σ x) = σ (j x)) ∧
      (¬ Boundary (fun x y : ↥D ↦ c x y) ↔
        ¬ Boundary (fun x y ↦ c (finiteStageEquiv U (r x)) (finiteStageEquiv U (r y)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨j, r, e, hj, hr, he⟩ := exists_local_stage_equiv U P v hp T
  exact ⟨j, r, hj, hr, boundary_on_subgroup D e (fun x ↦ (finiteStageEquiv U (r x)).val) he c⟩

/-- The same comparison with the choice of prime made above a prescribed
finite place. -/
theorem exists_local_transport_above {p : ℕ} (c : Gal(A/ℚ) → Gal(A/ℚ) → ZMod p) :
    ∃ P : Ideal (𝓞 A), P.IsPrime ∧ P.under (𝓞 K) = v.asIdeal ∧
      ∃ (j : S →+* T) (r : Gal(T/F) →ₜ* Gal(S/K)),
        (∀ x : K, j (algebraMap K S x) = algebraMap F T (algebraMap K F x)) ∧
        (∀ σ x, j (r σ x) = σ (j x)) ∧
        (¬ Boundary (fun x y : ↥(U.toSubgroup ⊓ stabilizer Gal(A/ℚ) P) ↦ c x y) ↔
          ¬ Boundary (fun x y ↦ c (finiteStageEquiv U (r x)) (finiteStageEquiv U (r y)))) := by
  obtain ⟨P, _, hP, hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal
    (⊥ : Ideal (𝓞 A)) (by rw [Ideal.under_bot]; exact bot_le)
  exact ⟨P, hP, hp, exists_local_transport U P v hp c⟩

end Nyll.NeukirchUchida.ArithmeticPlaces
