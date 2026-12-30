/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricResidues
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.RationalCoordinates

/-! # Transporting algebraic constants at a single divisor -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing IntermediateField

variable {A B : Type*} [Field A] [Field B] (k l : Type*) [Field k] [Field l]
    [Finite k] [Finite l] [Algebra k A] [Algebra l B]

local notation "X" => algebraicClosure k A
local notation "Y" => algebraicClosure l B

/-- Exact equality with a prescribed constant is equivalent to
membership of the difference in the maximal ideal. -/
theorem constantReduction_eq_iff (U : ValuationSubring A) (x : U) (a : X) :
    constantReduction k U a = residue U x ↔ (x : A) - (a : A) ∈ U.nonunits :=
  U.coefficientReduction_eq_iff (integral_constant k U) x a

omit [Finite k] in
private theorem range_constant [IsAlgClosed A] {R : Type*} [Field R]
    (i : X →+* R) (j : Y →+* R) (b : Y) : ∃ a, i a = j b := by
  have : IsAlgClosed X := IsAlgClosure.isAlgClosed k
  let _ : Algebra X R := i.toAlgebra
  have hm := map_constant_mem l X j b
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure X R)] at hm
  exact mem_bot.mp hm

/-- An arbitrary isomorphism of the two residues determines an
isomorphism on all algebraic constants, already before reduction. -/
theorem residue_constants [IsAlgClosed A] [IsAlgClosed B]
    (U : ValuationSubring A) (W : ValuationSubring B)
    (f : ResidueField W ≃+* ResidueField U) :
    ∃ e : Y ≃+* X, ∀ b : Y, constantReduction k U (e b) = f (constantReduction l W b) := by
  let i := constantReduction k U
  let j := f.toRingHom.comp (constantReduction l W)
  choose e he using range_constant k l i j
  have hi : Function.Injective e := fun _ _ h ↦ j.injective
    (by rw [← he, ← he, h])
  have hs : Function.Surjective e := by
    intro a
    obtain ⟨b, hb⟩ := range_constant l k j i a
    exact ⟨b, i.injective ((he b).trans hb)⟩
  let r : Y ≃+* X :=
    { Equiv.ofBijective e ⟨hi, hs⟩ with
      map_add' := fun a b ↦ by
        apply i.injective
        change i (e (a + b)) = i (e a + e b)
        rw [he, map_add, map_add, he, he]
      map_mul' := fun a b ↦ by
        apply i.injective
        change i (e (a * b)) = i (e a * e b)
        rw [he, map_mul, map_mul, he, he] }
  exact ⟨r, he⟩

end Nyll.NeukirchUchida.Positive
