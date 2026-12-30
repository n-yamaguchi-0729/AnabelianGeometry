/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.AbsoluteConstantFrobenius

/-! # Recovering the geometric constant extension from equivariance -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open FunctionField

section Torsion

/-- The algebraic constants in any extension of a finite field are
detected by multiplication alone. -/
theorem mem_constants_iff {S : Type*} [Field S] (k : Type*) [Field k] [Finite k]
    [Algebra k S] (x : S) :
    x ∈ separableClosure k S ↔ x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    let E := IntermediateField.adjoin k ({x} : Set S)
    have : FiniteDimensional k E :=
      IntermediateField.adjoin.finiteDimensional (mem_separableClosure_iff.mp h).isIntegral
    have : Finite E := Module.finite_of_finite k
    let := Fintype.ofFinite E
    let z : E := ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
    have hn : z ≠ 0 := fun e ↦ hx (congrArg (fun y : E ↦ (y : S)) e)
    exact Or.inr ⟨Fintype.card E - 1, Nat.sub_pos_of_lt Fintype.one_lt_card,
      congrArg (fun y : E ↦ (y : S)) (FiniteField.pow_card_sub_one_eq_one z hn)⟩
  · rintro (rfl | ⟨n, hn, he⟩)
    · exact (separableClosure k S).zero_mem
    apply mem_separableClosure_iff.mpr
    apply PerfectField.separable_of_irreducible
    apply minpoly.irreducible
    exact IsIntegral.of_pow hn (he.symm ▸ isIntegral_one)

end Torsion

variable {K L S T : Type*} [Field K] [Field L] [Field S] [Field T]
    [Algebra K S] [Algebra L T] [IsGalois K S] [IsGalois L T]
    [IsSepClosed S] [IsSepClosed T] (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra k S] [Algebra l T]
    [IsScalarTower k K S] [IsScalarTower l L T]

local notation "G" => IntermediateField.adjoin K (separableClosure k S : Set S)
local notation "H" => IntermediateField.adjoin L (separableClosure l T : Set T)

variable (φ : Gal(S/K) ≃ₜ* Gal(T/L)) (f : S ≃* T)
    (he : ∀ g x, f (g x) = φ g (f x))

include he in
omit [IsGalois K S] [IsGalois L T] in
/-- Equivariance identifies the kernels of the two actions on the
algebraic constants, without prior compatibility with a base field. -/
theorem geometric_fixing (g : Gal(S/K)) :
    g ∈ (G).fixingSubgroup ↔ φ g ∈ (H).fixingSubgroup := by
  rw [← absoluteConstantDegree_ker k K S, ← absoluteConstantDegree_ker l L T,
    MonoidHom.mem_ker, MonoidHom.mem_ker]
  change absoluteConstantDegree k K S g = 1 ↔ absoluteConstantDegree l L T (φ g) = 1
  rw [absoluteConstantDegree_eq_one_iff, absoluteConstantDegree_eq_one_iff]
  have hc (x : S) : f x ∈ separableClosure l T ↔ x ∈ separableClosure k S := by
    simp only [mem_constants_iff, map_eq_zero, ← map_pow, MulEquiv.map_eq_one_iff]
  constructor
  · intro hg y
    obtain ⟨x, hx⟩ := f.surjective (y : T)
    have hu := hg ⟨x, (hc x).mp (hx.symm ▸ y.property)⟩
    change g x = x at hu
    rw [← hx, ← he, hu]
  · intro hg x
    apply f.injective
    rw [he]
    exact hg ⟨f x, (hc x).mpr x.property⟩

include he in
/-- Equivariance preserves the entire compositum with the algebraic constants. -/
theorem geometric_mem (x : S) : x ∈ G ↔ f x ∈ H := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup G, ← InfiniteGalois.fixedField_fixingSubgroup H,
    IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx s hs
    obtain ⟨g, rfl⟩ := φ.surjective s
    rw [← he, hx _ ((geometric_fixing k l φ f he g).mpr hs)]
  · intro hx g hg
    apply f.injective
    rw [he]
    exact hx _ ((geometric_fixing k l φ f he g).mp hg)

/-- Restriction to the geometric constant extension. -/
def geometricMultiplication : G ≃* H where
  toFun x := ⟨f x, (geometric_mem k l φ f he x).mp x.property⟩
  invFun y := ⟨f.symm y, (geometric_mem k l φ f he _).mpr
    (by rw [f.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv y := Subtype.ext (f.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul f (x : S) (y : S))

end Nyll.NeukirchUchida.Positive
