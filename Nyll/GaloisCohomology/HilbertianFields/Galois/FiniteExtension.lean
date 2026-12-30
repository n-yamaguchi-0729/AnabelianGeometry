/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.ConstantExtension
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Finite separable extensions of Hilbertian fields

After a finite separable extension, one can still choose all the
specialization parameters in the original Hilbertian field.
See Fried–Jarden, Corollary 13.2.3.
-/

@[expose] public section

namespace HilbertianFields

open Filter IntermediateField Polynomial

universe u v

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- A Hilbert point remains a Hilbert point under any finite separable
extension of the constant field. -/
theorem IsHilbertPoint.finite_extension {I ι : Type*} {D : Ultrafilter I}
    {x : ι → Germ D.toFilter K} (hx : IsHilbertPoint K x)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsHilbertPoint L (germMap (E := L) D ∘ x) := by
  obtain ⟨t, ht⟩ := Field.exists_primitive_element K L
  let Ω := SeparableClosure L
  let : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsSepClosure K Ω := ⟨inferInstance, Algebra.IsSeparable.trans K L Ω⟩
  exact hx.simple_separable Ω ht

/-- A separable Hilbert set over a finite separable extension contains a
tuple with coordinates in the Hilbertian ground field. -/
theorem IsHilbertian.finite_hilbertSet (hK : IsHilbertian K) {ι : Type} [Finite ι]
    (s : Finset (Polynomial (MvPolynomial ι E))) (q : MvPolynomial ι E) (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι E)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι E)))).Separable) :
    ∃ a : ι → K, algebraMap K E ∘ a ∈ hilbertSet s q := by
  obtain ⟨D, hx⟩ := hK.exists_hilbertPoint ι
  have he := hx.finite_extension E
  rw [germMap_tuple] at he
  exact (he.eventually_mem_hilbertSet s q hq hs).exists

/-- Irreducibility over a finite separable extension can be retained by
a specialization in the ground field. -/
theorem IsHilbertian.finite_specialization (hK : IsHilbertian K) {ι : Type} [Finite ι]
    (f : Polynomial (MvPolynomial ι E))
    (hi : Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι E)))))
    (hs : (f.map (algebraMap _ (FractionRing (MvPolynomial ι E)))).Separable) :
    ∃ a : ι → K, Irreducible (f.map (MvPolynomial.eval (algebraMap K E ∘ a))) := by
  obtain ⟨a, _, ha⟩ := hK.finite_hilbertSet {f} 1 one_ne_zero (by simpa using And.intro hi hs)
  exact ⟨a, ha f (Finset.mem_singleton_self _)⟩

/-- Hilbertianity ascends along finite separable extensions. -/
theorem IsHilbertian.finite_extension (hK : IsHilbertian K)
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsHilbertian L := by
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := hK.finite_hilbertSet s q hq hs
  exact ⟨_, ha⟩

end HilbertianFields
