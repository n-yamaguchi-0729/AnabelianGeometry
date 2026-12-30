/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Brauer.Local
public import Nyll.NeukirchUchida.Brauer.Global
public import Nyll.NeukirchUchida.ArithmeticPlaces.NumberField

/-!
# Neukirch–Uchida for number fields

The local class and global detection distinguish the stabilizers of primes
in the rational absolute Galois group. Simultaneous conjugacy of the two
embeddings gives the unique realization of the prescribed isomorphism.
-/

public section

namespace Nyll.NeukirchUchida

open ArithmeticPlaces Detection

theorem localCriteria (A : Type*) [Field A] [CharZero A] [IsAlgClosure ℚ A]
    (p : ℕ) (hp : p.Prime) : LocalCriteria A p := by
  have : Fact p.Prime := ⟨hp⟩
  exact localCriteria_of_arithmetic A p numberDetection completion_hasLocalClass

/-- Every topological isomorphism of absolute Galois groups of number fields
is induced by a unique isomorphism of the chosen algebraic closures. -/
theorem pointed_numberField (K L A B : Type*) [Field K] [Field L] [Field A] [Field B]
    [NumberField K] [NumberField L] [Algebra K A] [Algebra L B]
    [IsAlgClosure K A] [IsAlgClosure L B] : Pointed K L A B := by
  intro φ
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
  have : IsAlgClosure ℚ A := isAlgClosure_rat K
  have : IsAlgClosure ℚ B := isAlgClosure_rat L
  let e := (IsAlgClosure.equiv ℚ B A).toRingEquiv
  let i := absoluteEmbedding K (RingEquiv.refl A)
  let j := (absoluteEmbedding L e).comp φ.toMulEquiv.toMonoidHom
  have hi := absoluteEmbedding_isOpenEmbedding K (RingEquiv.refl A)
  have hj := (absoluteEmbedding_isOpenEmbedding L e).comp φ.toHomeomorph.isOpenEmbedding
  exact existsUnique_of_absolute_conjugacy φ e
    (conjugate_of_localCriteria (localCriteria A) i j hi hj)

end Nyll.NeukirchUchida
