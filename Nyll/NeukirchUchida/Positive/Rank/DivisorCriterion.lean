/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.IndependentAt
public import Nyll.NeukirchUchida.Positive.Rank.PrimeResidueDegree
public import Nyll.NeukirchUchida.Positive.Rank.Divisorial
public import Nyll.NeukirchUchida.Positive.Rank.PureResidue
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.AlgebraicCoordinates

/-! # Recognizing prime divisors from coordinates of the algebraic closure -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing AlgebraicCurve
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsAlgClosure K A]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]

/-- Independent reductions of functions in the closure suffice to
recognize a prime divisor of the ground field. -/
theorem IndependentAt.divisor {U : ValuationSubring A}
    {t : Fin d → A} (hi : IndependentAt p U t) (hn : U ≠ ⊤)
    (hd : Algebra.trdeg (ZMod p) K = ↑(d + 1)) :
    IsDivisorial (ZMod p) (U.comap (algebraMap K A)) := by
  let T := U.comap (algebraMap K A)
  have hT : T ≠ ⊤ := mt (ValuationSubring.eq_top_of_comap_eq_top U) hn
  obtain ⟨M, j, hM, he, ht, hv, _⟩ := residue_coefficient_field p T hT
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  have := (residue_perfection_galois K U p).1
  obtain ⟨r, s, _, hs⟩ := hi
  have : IsScalarTower (ZMod p) (ResidueField T) (ResidueField U) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have hl : (d : Cardinal) ≤ Algebra.trdeg (ZMod p) (ResidueField T) :=
    dimension_of_algebraic_coordinates hs (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
  rw [hd, Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at ht
  apply isDivisorial_of_coefficient_field M hT
  rw [ht.antisymm (hl.trans_eq he.symm), hd, Nat.cast_succ]

end Nyll.NeukirchUchida.Positive
