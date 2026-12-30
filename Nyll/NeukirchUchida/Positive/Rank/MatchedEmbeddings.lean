/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.StableLimit
public import Nyll.NeukirchUchida.Positive.FrobeniusDescent

/-! # Embedding tests inside matched finite Galois extensions -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include l in
private theorem power_of_fixed_level {F H : Type*} [Field F] [Field H] [Algebra K F]
    [Algebra L H] [FiniteDimensional L H] (j : F →+* A)
    (hj : ∀ x, algebraMap K A x = j (algebraMap K F x)) (i : H →+* A)
    (hi : ∀ g : Gal(A/K), (∀ x, g (j x) = j x) → ∀ y, g (i y) = i y) :
    ∃ (n : ℕ) (u : H →+* F), ∀ x, j (u x) = i x ^ ringExpChar F ^ n := by
  let _ : Algebra F A := j.toAlgebra
  have : IsScalarTower K F A := IsScalarTower.of_algebraMap_eq hj
  have : IsAlgClosure F A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  let _ : Algebra l H := ((algebraMap L H).comp (algebraMap l L)).toAlgebra
  have : IsScalarTower l L H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType l H := Algebra.EssFiniteType.comp l L H
  apply embedding_of_perfection (E := F) l (ringExpChar F) i
  intro x
  apply (mem_perfection_iff_fixed _).mpr
  intro g
  exact hi (g.restrictScalars K) g.commutes x

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B
local notation "Matched" => Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ)

variable {E : FiniteGaloisIntermediateField K (separableClosure K A)}
    {D : FiniteGaloisIntermediateField L (separableClosure L B)}

/-- A one-sided stabilizer test for an embedding of matched fields
can be checked on their finite Galois groups alone. -/
theorem matched_stabilizers_iff (m : Matched E D) (i : D →+* E) :
    (∀ (x : D) (g : Gal(A/K)), φ g (sepLevelMap D x) = sepLevelMap D x →
      g (sepLevelMap E (i x)) = sepLevelMap E (i x)) ↔
      ∀ (x : D) (σ : Gal(E/K)), m.equiv σ x = x → σ (i x) = i x := by
  let r (g : Gal(A/K)) :=
    AlgEquiv.restrictNormalHom E.toIntermediateField (separableGalois K A g)
  have hr : Function.Surjective r :=
    (AlgEquiv.restrictNormalHom_surjective S).comp (separableGalois K A).surjective
  have hD (x : D) (g : Gal(A/K)) :
      sepLevelMap D (m.equiv (r g) x) = φ g (sepLevelMap D x) := by
    unfold r
    rw [m.equiv_restrict, onSeparables_apply]
    exact sepLevelMap_action D (φ g) x
  have hE (y : E) (g : Gal(A/K)) :
      sepLevelMap E (r g y) = g (sepLevelMap E y) := sepLevelMap_action E g y
  constructor
  · intro h x σ hx
    obtain ⟨g, rfl⟩ := hr σ
    apply (sepLevelMap E).injective
    rw [hE]
    exact h x g (by rw [← hD, hx])
  intro h x g hx
  rw [← hD] at hx
  rw [← hE, h x (r g) ((sepLevelMap D).injective hx)]

include l in
/-- A common Frobenius exponent places all the images of one
matched level inside its partner. -/
theorem matched_power_embedding (m : Matched E D) (i : D →+* A)
    (hi : ∀ (x : D) (g : Gal(A/K)), φ g (sepLevelMap D x) = sepLevelMap D x →
      g (i x) = i x) :
    ∃ (n : ℕ) (j : D →+* E), ∀ x, sepLevelMap E (j x) = i x ^ ringExpChar E ^ n := by
  exact power_of_fixed_level (K := K) (L := L) l (sepLevelMap E) (fun _ ↦ rfl) i
    (fun g hg y ↦ hi y g ((fixes_level m g).mp hg y))

include l in
/-- On a matched pair of Galois levels one may require the embedding
to land in the first finite level. The Frobenius exponent used to
achieve this need not be the same for different pairs. -/
theorem matched_embedding_iff (m : Matched E D) :
    (∃ i : D →+* A, ∀ (x : D) (g : Gal(A/K)), φ g (sepLevelMap D x) = sepLevelMap D x →
      g (i x) = i x) ↔ ∃ j : D →+* E,
        ∀ (x : D) (σ : Gal(E/K)), m.equiv σ x = x → σ (j x) = j x := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨n, j, hj⟩ := matched_power_embedding l φ m i hi
    refine ⟨j, (matched_stabilizers_iff φ m j).mp ?_⟩
    intro x g hg
    rw [hj, map_pow, hi x g hg]
  rintro ⟨j, hj⟩
  exact ⟨(sepLevelMap E).comp j, (matched_stabilizers_iff φ m j).mpr hj⟩

include l in
/-- The same power which places the image in the matched level also
maps the entire base field into the other base field. -/
theorem matched_power_over_base (m : Matched E D) (i : D →+* A)
    (hi : ∀ (x : D) (g : Gal(A/K)), φ g (sepLevelMap D x) = sepLevelMap D x →
      g (i x) = i x) :
    ∃ (n : ℕ) (j : D →+* E), (∀ a : L, j (algebraMap L D a) ∈ (algebraMap K E).range) ∧
      ∀ x, sepLevelMap E (j x) = i x ^ ringExpChar E ^ n := by
  obtain ⟨n, j, hj⟩ := matched_power_embedding l φ m i hi
  refine ⟨n, j, ?_, hj⟩
  intro a
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr
  intro σ
  refine (matched_stabilizers_iff φ m j).mp ?_ _ σ ((m.equiv σ).commutes a)
  intro x g hg
  rw [hj, map_pow, hi x g hg]

end Nyll.NeukirchUchida.Positive
