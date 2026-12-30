/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.GeometricResidues
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # The projected product condition on one residue function -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Filter IsLocalRing

universe w

variable {A : Type w} {B ι : Type*} [Field A] [Field B] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) A] (l : Ultrafilter ι) (U : ι → ValuationSubring A)
    (W : ι → ValuationSubring B) (f : ∀ i, ResidueField (W i) →+* ResidueField (U i))

local notation "C" => algebraicClosure (ZMod p) A

/-- A family of projected products for one matched residue function.
The index set and coefficient field are allowed to depend on the
function and the desired geometric bound. The subset carrying the
product may also depend on the place. -/
def ProjectedResidue (x : B) (n : ℕ) (G : RingAut A → Prop) : Prop :=
  ∃ (J R : Type w) (_ : Fintype J) (_ : Field R) (_ : Algebra R A)
    (q : J) (s : ι → Finset J) (y : ∀ i, J → ResidueField (U i)) (w : Finset C),
    Fintype.card J ≤ n ∧ 2 * Fintype.card J < w.card ∧
    (∀ g : RingAut A, (∀ z : C, g z = z) → G g →
      ∀ u : R, g (algebraMap R A u) = algebraMap R A u) ∧
    (∀ᶠ i in l, q ∈ s i) ∧
    (∀ᶠ i in l, ∃ hx : x ∈ W i, y i q = f i (residue (W i) ⟨x, hx⟩)) ∧
    ∀ b ∈ w, ∃ (m : ℕ) (u : Rˣ), m ≠ 0 ∧
      ∀ᶠ i in l, ∃ z : U i, (z : A) = algebraMap R A u ∧ IsUnit z ∧ ∃ c : C,
        (∏ r ∈ s i, (y i r - constantReduction (ZMod p) (U i) b)) ^ m =
          residue (U i) z * constantReduction (ZMod p) (U i) c

end Nyll.NeukirchUchida.Positive
