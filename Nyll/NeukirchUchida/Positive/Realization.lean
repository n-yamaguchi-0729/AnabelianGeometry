/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.GeometricInduction
public import Nyll.NeukirchUchida.Positive.RealizationStep

/-! # The absolute Isom correspondence over finite fields in positive dimension -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

universe u v w z u' v'

/-- Realization in every positive transcendence degree over the prime field. -/
theorem realizationAt (p : ℕ) [Fact p.Prime] (d : ℕ) :
    RealizationAt.{u, v, w, z} p (d + 1) :=
  realizationAt_of_curve p (realizationAt_one p) d

variable {K : Type u} {L : Type v} {A : Type w} {B : Type z}
    [Field K] [Field L] [Field A] [Field B] [Algebra K A] [Algebra L B]
    [IsAlgClosure K A] [IsAlgClosure L B] [Infinite K]

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

section

variable (k : Type u') (l : Type v') [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]

include k l

/-- Isomorphisms of the perfections, up to integral powers of Frobenius,
correspond contravariantly to outer isomorphisms of the absolute Galois groups.
The finite ground fields and the universes of the two closures may differ. -/
theorem outerMap_bijective (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Bijective (outerMap (K := K) (L := L) (A := A) (B := B) p) :=
  (outerMap_bijective_iff_realizationAt.{u, v, w, z, u', v'} p).mpr
    (realizationAt p) K L A B k l

/-- Pointed realization, including the exact ambiguity on the algebraic closures. -/
theorem realization_frobenius (p : ℕ) [Fact p.Prime] [CharP K p]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    ∃ e : B ≃+* A, ∀ f : B ≃+* A,
      (∀ (g : Gal(A/K)) (x : B), φ g x = f.symm (g (f x))) ↔
        (frobeniusSetoid p B A).r e f := by
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  obtain ⟨e, he⟩ := (surjective_iff_realization p).mp
    (outerMap_bijective (K := K) (L := L) (A := A) (B := B) k l p).2 φ
  exact ⟨e, fun _ ↦ realization_iff_frobenius (k := k) φ he⟩

/-- A specified continuous isomorphism is induced by an isomorphism of
algebraic closures, with no prescribed action on the finite ground fields. -/
theorem realization (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    ∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)) := by
  obtain h | ⟨p, hp, hc⟩ := CharP.exists' k
  · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact False.elim (not_finite k)
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  exact (surjective_iff_realization p).mp
    (outerMap_bijective (K := K) (L := L) (A := A) (B := B) k l p).2 φ

/-- The absolute Galois group determines the perfection of an infinite
finitely generated field of positive characteristic. -/
theorem nonempty_iso_iff :
    Nonempty (Gal(A/K) ≃ₜ* Gal(B/L)) ↔ Nonempty (Q ≃+* P) := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨e, he⟩ := realization k l φ
    exact ⟨base φ e he⟩
  rintro ⟨τ⟩
  exact ⟨(toOuter τ).out⟩

end

/-- The Isom equivalence, with the canonical contravariant map as its forward map. -/
def outerEquiv (k : Type u') (l : Type v') [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Quotient (frobeniusSetoid p Q P) ≃ Quotient (outerSetoid Gal(A/K) Gal(B/L)) :=
  Equiv.ofBijective (outerMap p) (outerMap_bijective k l p)

end Nyll.NeukirchUchida.Positive
