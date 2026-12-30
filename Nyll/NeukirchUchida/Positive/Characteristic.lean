/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Obstruction
public import Nyll.NeukirchUchida.Positive.SeparableGalois
public import Nyll.GaloisCohomology.ArtinSchreier.FormalHilbert90

/-! # Recovery of positive characteristic from the absolute Galois group -/

public section

namespace Nyll.NeukirchUchida.Positive

open AbFaithfulness

variable {k K A : Type*} [Field k] [Finite k] [Field K] [Infinite K]
    [Algebra k K] [Algebra.EssFiniteType k K] {ℓ : ℕ} [hp : Fact ℓ.Prime]

/-- The trivial orientation test depends only on the topological group. -/
theorem trivial_iff_of_equiv {G G' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (φ : G ≃ₜ* G') :
    FormalHilbert90 (1 : Orientation ℓ G) ↔ FormalHilbert90 (1 : Orientation ℓ G') :=
  ⟨fun h ↦ formalHilbert90_comp_continuousMulEquiv 1 φ.symm h,
    fun h ↦ formalHilbert90_comp_continuousMulEquiv 1 φ h⟩

include k in
/-- Over an infinite finitely generated field over a finite field the
characteristic is the unique prime for which the trivial orientation
satisfies formal Hilbert 90 on the absolute Galois group. -/
theorem charP_iff_formalHilbert90 (S : Type*) [Field S] [Algebra K S] [IsSepClosure K S] :
    CharP K ℓ ↔ FormalHilbert90 (1 : Orientation ℓ Gal(S/K)) := by
  constructor
  · intro h
    have : IsSepClosed S := IsSepClosure.sep_closed K
    have : CharP S ℓ := charP_of_injective_ringHom (algebraMap K S).injective ℓ
    exact formalHilbert90_galois_of_charP ℓ K S 1 (fun _ ↦ map_one _)
  intro hf
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  by_contra h
  have : NeZero (ℓ : S) := ⟨by rw [← map_natCast (algebraMap K S)]; exact (map_ne_zero _).mpr h⟩
  let := ((algebraMap K S).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact not_trivial_of_invertible (k := k) hf

include k in
/-- The test can use an arbitrary algebraic closure, including over
an imperfect ground field. -/
theorem charP_iff_formalHilbert90_algebraic (A : Type*) [Field A] [Algebra K A]
    [IsAlgClosure K A] : CharP K ℓ ↔ FormalHilbert90 (1 : Orientation ℓ Gal(A/K)) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  exact (charP_iff_formalHilbert90 (k := k) (separableClosure K A)).trans
    (trivial_iff_of_equiv (separableGalois K A)).symm

variable {l L B : Type*} [Field l] [Finite l] [Field L] [Infinite L]
    [Algebra l L] [Algebra.EssFiniteType l L] [Field A] [Field B] [Algebra K A] [Algebra L B]

include k l in
/-- The two positive characteristics must agree. Neither the prime nor
an identification of the finite constant fields is required as input. -/
theorem ringChar_eq_of_iso [IsAlgClosure K A] [IsAlgClosure L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : ringChar K = ringChar L := by
  obtain h | ⟨p, hp', h⟩ := CharP.exists' k
  · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact False.elim (not_finite k)
  have hK : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP L p := (charP_iff_formalHilbert90_algebraic (k := l) B).mpr
    ((trivial_iff_of_equiv φ).mp ((charP_iff_formalHilbert90_algebraic (k := k) A).mp hK))
  exact (ringChar.eq K p).trans (ringChar.eq L p).symm

end Nyll.NeukirchUchida.Positive
