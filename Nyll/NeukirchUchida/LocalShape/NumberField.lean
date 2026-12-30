/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Finite
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.Over

/-!
# Large quotients at a prime of a number field

The action of a finite decomposition subgroup on the residue field has
cyclic image. Its kernel acts through the tame character and wild inertia.
-/

public section

open NumberField MulAction Ideal
open scoped Pointwise

namespace Nyll.NeukirchUchida.LocalShape

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]

private theorem large_of_residue {G R : Type*} [Group G] [Finite G] [CommRing R]
    [MulSemiringAction G R] [FaithfulSMul G R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥)
    {r : ℕ} [Finite (R ⧸ P)] [Fact r.Prime] [CharP (R ⧸ P) r]
    {C : Type*} [Group C] [IsCyclic C] (ρ : stabilizer G P →* C)
    (hρ : ρ.ker = P.inertia (stabilizer G P))
    (D : Subgroup G) (hle : D ≤ stabilizer G P)
    (f : D →* (Fin 3 → Multiplicative (ZMod p))) (hf : Function.Surjective f) :
    p = r ∧
      ∃ x : D, f x ≠ 1 ∧ ∀ U : Subgroup D, ¬p ∣ U.index → x ∈ U := by
  let q := ρ.comp (Subgroup.inclusion hle)
  have hI (g : q.ker) (x : R) : g • x - x ∈ P := by
    have he : Subgroup.inclusion hle g.val ∈ ρ.ker := g.property
    rw [hρ] at he
    exact he x
  exact finite_large (G := D) (r := r) hP
    (fun g : D ↦ hle g.property) q hI f hf

/-- A large quotient of a finite decomposition subgroup detects the rational
prime below and detects an element in every subgroup of index prime to it. -/
theorem large_numberField (P : Ideal (𝓞 E)) [P.IsPrime] (hp : P.under ℤ ≠ ⊥)
    (D : Subgroup Gal(E/ℚ)) (hle : D ≤ stabilizer Gal(E/ℚ) P)
    (f : D →* (Fin 3 → Multiplicative (ZMod p))) (hf : Function.Surjective f) :
    p = absNorm (P.under ℤ) ∧
      ∃ x : D, f x ≠ 1 ∧ ∀ U : Subgroup D, ¬p ∣ U.index → x ∈ U := by
  have hP : P ≠ ⊥ := fun h ↦ hp (by rw [h, under_bot])
  have : NeZero P := ⟨hP⟩
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  have : (P.under ℤ).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field (P.under ℤ)
  have : Fact (absNorm (P.under ℤ)).Prime := ⟨Nat.absNorm_under_prime P⟩
  have : CharP (𝓞 E ⧸ P) (absNorm (P.under ℤ)) := ringChar.eq_iff.mp (ringChar_quot P)
  have : FaithfulSMul Gal(E/ℚ) (𝓞 E) := IsGaloisGroup.faithful ℤ
  exact large_of_residue (G := Gal(E/ℚ)) (r := absNorm (P.under ℤ)) P hP
    (Ideal.Quotient.stabilizerHom P (P.under ℤ) Gal(E/ℚ))
    (Ideal.Quotient.ker_stabilizerHom _ _ _) D hle f hf

end Nyll.NeukirchUchida.LocalShape
