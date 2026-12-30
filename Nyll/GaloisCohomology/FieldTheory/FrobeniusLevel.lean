/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Separating automorphisms on one finite field -/

@[expose] public section

universe u

open IntermediateField Module

namespace GaloisCohomology

variable {Ω : Type u} {Ω' ι : Type*} [Field Ω] [Field Ω'] (p : ℕ)

/-- Two field isomorphisms have the same Frobenius orbit if applying
some nonnegative powers of Frobenius makes them agree. -/
def SameFrobeniusOrbit (f g : Ω ≃+* Ω') : Prop :=
  ∃ i j : ℕ, ∀ x : Ω, f x ^ p ^ i = g x ^ p ^ j

variable [hp : Fact p.Prime] [Algebra (ZMod p) Ω]

private theorem restrict_frobenius (E : IntermediateField (ZMod p) Ω) [Finite E]
    (f : Ω ≃+* Ω) :
    ∃ r < finrank (ZMod p) E, ∀ x : E, f x = (x : Ω) ^ p ^ r := by
  let g : Gal(Ω/ZMod p) := AlgEquiv.ofCommutes f fun x ↦ DFunLike.congr_fun
    (RingHom.ext_zmod (f.toRingHom.comp (algebraMap (ZMod p) Ω)) (algebraMap (ZMod p) Ω)) x
  obtain ⟨r, hr⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (ZMod p) E).2 (g.restrictNormal E)
  refine ⟨r.val, r.isLt, fun x ↦ ?_⟩
  change g (algebraMap E Ω x) = algebraMap E Ω x ^ p ^ r.val
  rw [← g.restrictNormal_commutes E, ← hr, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card, map_pow]

variable [Infinite Ω] [Algebra.IsAlgebraic (ZMod p) Ω]

private theorem exists_large_level (S : Set Ω) (hS : S.Finite) (n : ℕ) :
    ∃ E : IntermediateField (ZMod p) Ω, Finite E ∧ n ≤ finrank (ZMod p) E ∧ S ⊆ E := by
  let z : Fin (p ^ n) → Ω := fun i ↦ Infinite.natEmbedding Ω i.val
  let T := S ∪ Set.range z
  let E := adjoin (ZMod p) T
  have : Finite T := Set.finite_coe_iff.mpr (hS.union (Set.finite_range z))
  have : FiniteDimensional (ZMod p) E :=
    finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have hE : Finite E := Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite E
  refine ⟨E, hE, ?_, fun _ hx ↦ subset_adjoin _ _ (Or.inl hx)⟩
  let u : Fin (p ^ n) → E := fun i ↦ ⟨z i, subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)⟩
  have hu : Function.Injective u := fun _ _ h ↦ Fin.ext
    ((Infinite.natEmbedding Ω).injective (congrArg Subtype.val h))
  have hl := Fintype.card_le_of_injective u hu
  rw [Fintype.card_fin, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hl
  exact (pow_le_pow_iff_right₀ hp.out.one_lt).mp hl

/-- Automorphisms outside the integral Frobenius orbit of the identity
restrict to powers on a common finite field. The exponents avoid both
ends of the residue interval by an arbitrarily large margin. -/
theorem exists_separated_frobenius_level [Finite ι] (f : ι → Ω ≃+* Ω)
    (hf : ∀ i, ¬SameFrobeniusOrbit p (f i) (RingEquiv.refl Ω)) (n : ℕ) :
    ∃ E : IntermediateField (ZMod p) Ω, Finite E ∧ n ≤ finrank (ZMod p) E ∧
      ∃ r : ι → ℕ, (∀ i, n ≤ r i ∧ r i + n ≤ finrank (ZMod p) E) ∧
        ∀ (i : ι) (x : E), f i x = (x : Ω) ^ p ^ r i := by
  have left (ij : ι × Fin n) : ∃ x : Ω, f ij.1 x ≠ x ^ p ^ ij.2.val := by
    by_contra! h
    exact hf ij.1 ⟨0, ij.2, fun x ↦ by rw [pow_zero, pow_one]; exact h x⟩
  have right (ij : ι × Fin n) : ∃ x : Ω, f ij.1 x ^ p ^ ij.2.val ≠ x := by
    by_contra! h
    exact hf ij.1 ⟨ij.2, 0, fun x ↦ by rw [pow_zero, pow_one]; exact h x⟩
  choose u hu using left
  choose v hv using right
  obtain ⟨E, hE, hm, hS⟩ := exists_large_level p _
    ((Set.finite_range u).union (Set.finite_range v)) n
  let := Fintype.ofFinite E
  choose r hr he using fun i ↦ restrict_frobenius p E (f i)
  refine ⟨E, hE, hm, r, ?_, he⟩
  intro i
  constructor
  · by_contra! h
    let ij : ι × Fin n := (i, ⟨r i, h⟩)
    exact hu ij (he i ⟨u ij, hS (Or.inl ⟨ij, rfl⟩)⟩)
  by_contra! h
  have hl := (hr i).le
  let ij : ι × Fin n := (i, ⟨finrank (ZMod p) E - r i, by omega⟩)
  let x : E := ⟨v ij, hS (Or.inr ⟨ij, rfl⟩)⟩
  have hc : Fintype.card E = p ^ finrank (ZMod p) E := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  apply hv ij
  change f i (x : Ω) ^ p ^ (finrank (ZMod p) E - r i) = (x : Ω)
  rw [he, ← pow_mul, ← pow_add, Nat.add_sub_of_le hl, ← hc]
  exact (map_pow (algebraMap E Ω) x (Fintype.card E)).symm.trans
    (congrArg (algebraMap E Ω) (FiniteField.pow_card x))

end GaloisCohomology
