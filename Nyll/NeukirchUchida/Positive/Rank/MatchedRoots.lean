/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.SeparableLevels
public import Nyll.NeukirchUchida.Positive.Tame.Period
public import Nyll.NeukirchUchida.Positive.KummerDescent

/-! # Prime-to-characteristic roots of unity on matched Galois levels -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {p ℓ : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]

private theorem separable_primitive [IsAlgClosure K A] [CharP K p] (hne : ℓ ≠ p) :
    ∃ ζ : separableClosure K A, IsPrimitiveRoot ζ ℓ := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have hc := (Nat.coprime_primes hp.out hℓ.out).mpr hne.symm
  have := neZero_cast A hc
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A 1
  rw [pow_one] at hζ
  let S := separableClosure K A
  have : CharP S p := charP_of_injective_ringHom (algebraMap K S).injective p
  have : IsPurelyInseparable S A := separableClosure.isPurelyInseparable K A
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem S p ζ
  exact ⟨z, IsPrimitiveRoot.of_map_of_injective (f := algebraMap S A)
    (hz.symm ▸ hζ.pow_of_coprime _ (hc.pow_left n)) (algebraMap S A).injective⟩

omit [hℓ : Fact ℓ.Prime] in
private theorem matched_above_roots [IsGalois K A] [IsGalois L B]
    (ψ : Gal(A/K) ≃ₜ* Gal(B/L)) {ζ : A} {ξ : B}
    (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ) :
    ∃ (D : FiniteGaloisIntermediateField K A) (C : FiniteGaloisIntermediateField L B),
      Matches ψ D C ∧ (∃ z : D, IsPrimitiveRoot z ℓ) ∧ ∃ w : C, IsPrimitiveRoot w ℓ := by
  let F := FiniteGaloisIntermediateField.adjoin L ({ξ} : Set B)
  obtain ⟨E, h⟩ := exists_match ψ.symm F
  let D := E ⊔ FiniteGaloisIntermediateField.adjoin K ({ζ} : Set A)
  obtain ⟨C, m⟩ := exists_match ψ D
  have he : F ≤ C := h.symm.mono m le_sup_left
  let z : D := ⟨ζ, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp le_sup_right⟩
  let w : C := ⟨ξ, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp he⟩
  exact ⟨D, C, m,
    ⟨z, IsPrimitiveRoot.of_map_of_injective (f := algebraMap D A) hζ (algebraMap D A).injective⟩,
    ⟨w, IsPrimitiveRoot.of_map_of_injective (f := algebraMap C B) hξ (algebraMap C B).injective⟩⟩

variable [IsAlgClosure K A] [IsAlgClosure L B] [CharP K p] {q : ℕ} [Fact q.Prime] [CharP L q]

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B

/-- A matched pair containing primitive roots on both sides. No
comparison of cyclotomic characters is needed. -/
theorem matched_roots (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (h₁ : ℓ ≠ p) (h₂ : ℓ ≠ q) :
    ∃ (D : FiniteGaloisIntermediateField K S) (C : FiniteGaloisIntermediateField L T),
      Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ) D C ∧
        (∃ z : D, IsPrimitiveRoot z ℓ) ∧ ∃ w : C, IsPrimitiveRoot w ℓ := by
  obtain ⟨ζ, hζ⟩ := separable_primitive (K := K) (A := A) h₁
  obtain ⟨ξ, hξ⟩ := separable_primitive (K := L) (A := B) h₂
  exact matched_above_roots (K := K) (L := L) (A := S) (B := T) (onSeparables φ) hζ hξ

end Nyll.NeukirchUchida.Positive
