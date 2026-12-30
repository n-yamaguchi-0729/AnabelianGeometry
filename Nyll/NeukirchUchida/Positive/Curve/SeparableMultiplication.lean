/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.LevelMultiplication
public import Nyll.NeukirchUchida.Positive.Curve.LevelAction
public import Nyll.NeukirchUchida.MatchedMultiplication

/-! # The equivariant multiplication on the entire separable closure -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B
local notation "Matched" => Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ)

variable {D : FiniteGaloisIntermediateField K (separableClosure K A)}
    {C : FiniteGaloisIntermediateField L (separableClosure L B)}

private theorem unique_curveTest (m : Matched D C) :
    ∃! f : D ≃* C, ∀ x : D, curveTest k l φ x (f x) :=
  ⟨levelMultiplication k l φ m, fun x u ↦ levelMultiplication_preserves k l φ m u x,
    fun f h ↦ (existsUnique_levelMultiplication k l φ m).choose_spec.2 f (fun u x ↦ h x u)⟩

/-- The matched finite-level maps glue equivariantly and preserve the places. -/
theorem exists_separableMultiplication :
    ∃ f : S ≃* T, (∀ (g : Gal(S/K)) x, f (g x) = onSeparables φ g (f x)) ∧
      PreservesPlaces (curveEquiv k l φ) (algebraMap S A) (algebraMap T B) f ∧
      ∀ (E : FiniteGaloisIntermediateField K S) (F : FiniteGaloisIntermediateField L T)
        (m : Matched E F) (x : E), f x = (levelMultiplication k l φ m x : T) := by
  obtain ⟨f, hg, ht, hf⟩ := glue_multiplication (K := K) (L := L) (A := S) (B := T)
    (onSeparables φ) (curveTest k l φ) (curveTest_action k l φ)
    (fun E F ↦ unique_curveTest (D := E) (C := F) k l φ)
  refine ⟨f, hg, fun u x ↦ ht x u, ?_⟩
  intro E F m x
  have he : (unique_curveTest k l φ m).choose = levelMultiplication k l φ m :=
    (unique_curveTest k l φ m).choose_spec.2 _
      (fun a u ↦ levelMultiplication_preserves k l φ m u a) |>.symm
  rw [hf E F m x, he]

/-- The unique finite equivalences agree on the separable closure. -/
def separableMultiplication : S ≃* T := (exists_separableMultiplication k l φ).choose

/-- The map on a function is the finite-level map computed in any
matched pair containing it. -/
theorem separableMultiplication_level (m : Matched D C) (x : D) :
    separableMultiplication k l φ x = (levelMultiplication k l φ m x : T) :=
  (exists_separableMultiplication k l φ).choose_spec.2.2 D C m x

/-- Equivariance holds for the original isomorphism on the separable closures. -/
theorem separableMultiplication_action (s : Gal(S/K)) (x : S) :
    separableMultiplication k l φ (s x) =
      onSeparables φ s (separableMultiplication k l φ x) :=
  (exists_separableMultiplication k l φ).choose_spec.1 s x

/-- The global map recovers the same valuations and principal units. -/
theorem separableMultiplication_preserves :
    PreservesPlaces (curveEquiv k l φ) (algebraMap S A) (algebraMap T B)
      (separableMultiplication k l φ) :=
  (exists_separableMultiplication k l φ).choose_spec.2.1

end Nyll.NeukirchUchida.Positive
