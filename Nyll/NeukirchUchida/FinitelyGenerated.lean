/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Induction

/-!
# The Neukirch–Uchida–Pop theorem in characteristic zero

Both fields are finitely generated over the rationals. The isomorphism
of their absolute Galois groups is specified, and neither the transcendence
degrees nor the actions on the algebraic numbers are assumed to agree.
-/

public section

namespace Nyll.NeukirchUchida

/-- Each topological isomorphism of absolute Galois groups comes from
a unique contravariant isomorphism of the chosen algebraic closures,
which restricts to an isomorphism of the base fields. -/
theorem pointed_finitelyGenerated (K L A B : Type*) [Field K] [Field L] [Field A] [Field B]
    [CharZero K] [CharZero L] [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B] :
    Pointed K L A B := by
  intro φ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 ℚ K)
  have hd' : Algebra.trdeg ℚ L = d := by
    have ht := Horizontal.trdeg_eq_of_iso φ
    rw [hd, Cardinal.lift_natCast] at ht
    exact Cardinal.lift_eq_natCast_iff.mp ht.symm
  exact Horizontal.pointedAt d K L A B hd hd' φ

end Nyll.NeukirchUchida
