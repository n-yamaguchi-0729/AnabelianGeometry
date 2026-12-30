/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.KummerCoefficients
public import Nyll.NeukirchUchida.Positive.Curve.GeometricTorsion

/-! # Reduction along a chosen embedding of the algebraic constants -/

@[expose] public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField
open Horizontal (mem_of_pow_mem)

variable {Ω A : Type*} [Field Ω] [Field A] (k : Type*) [Field k] [Finite k]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (i : Ω →+* A) (U : ValuationSubring A)

include k in
/-- Every embedding of a field algebraic over a finite field takes values
in the valuation ring. No coefficient structure on the target is needed. -/
theorem constant_embedding_mem (c : Ω) : i c ∈ U := by
  have hc : c ∈ separableClosure k Ω := mem_separableClosure_iff.mpr
    (PerfectField.separable_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral c)))
  rcases (mem_constants_iff k c).mp hc with rfl | ⟨n, hn, he⟩
  · rw [map_zero]
    exact U.zero_mem
  have : NeZero n := ⟨hn.ne'⟩
  apply mem_of_pow_mem U (n := n)
  rw [← map_pow, he, map_one]
  exact U.one_mem

/-- Reduce a chosen copy of the constants at a valuation. -/
noncomputable def reduceConstants : Ω →+* ResidueField U :=
  (residue U).comp (i.codRestrict U (constant_embedding_mem k i U))

variable [IsAlgClosed Ω]

include k in
private theorem constant_range (j : Ω →+* A) (x : Ω) : ∃ y, j y = i x := by
  have hx : x ∈ separableClosure k Ω := mem_separableClosure_iff.mpr
    (PerfectField.separable_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)))
  rcases (mem_constants_iff k x).mp hx with rfl | ⟨n, hn, he⟩
  · exact ⟨0, by rw [map_zero, map_zero]⟩
  have : NeZero n := ⟨hn.ne'⟩
  let x' := rootsOfUnity.mkOfPowEq (i x) (n := n) (by rw [← map_pow, he, map_one])
  obtain ⟨y, hy⟩ := (rootsFromConstants j n).surjective x'
  exact ⟨y.val.val, congrArg (fun z : rootsOfUnity n A ↦ z.val.val) hy⟩

include k in
/-- Two embeddings of the algebraic closure of a finite field into a common
field differ by an automorphism of the constants. -/
theorem exists_constant_automorphism (j : Ω →+* A) :
    ∃ ρ : Ω ≃+* Ω, ∀ x, j (ρ x) = i x := by
  choose f hf using constant_range k i j
  have h : Function.Bijective f := by
    refine ⟨fun a b he ↦ i.injective ?_, fun a ↦ ?_⟩
    · rw [← hf, ← hf, he]
    obtain ⟨b, hb⟩ := constant_range k j i a
    exact ⟨b, j.injective ((hf b).trans hb)⟩
  let e : Ω ≃+* Ω := {
    toEquiv := Equiv.ofBijective f h
    map_mul' := fun a b ↦ j.injective (show j (f (a * b)) = j (f a * f b) by
      rw [hf, map_mul, map_mul, hf, hf])
    map_add' := fun a b ↦ j.injective (show j (f (a + b)) = j (f a + f b) by
      rw [hf, map_add, map_add, hf, hf]) }
  exact ⟨e, hf⟩

end Nyll.NeukirchUchida.Positive
