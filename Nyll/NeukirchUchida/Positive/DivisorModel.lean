/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorTower
public import Mathlib.Algebra.Field.ZMod

/-! # Testing divisorial valuations on different finite-type models -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.EssFiniteType (ZMod p) K]
    {U : ValuationSubring A} (R : Type*) [Field R] [Algebra R A] [Algebra.IsAlgebraic R A]
    [Algebra (ZMod p) R] [Algebra.EssFiniteType (ZMod p) R]

/-- Divisoriality can be tested on any finitely generated subfield with
the same algebraic ambient extension, including the rational field of a
projection. The subfields need not be nested. -/
theorem divisorial_iff_model :
    IsDivisorial (ZMod p) (U.comap (algebraMap K A)) ↔
      IsDivisorial (ZMod p) (U.comap (algebraMap R A)) := by
  have : CharP A p := charP_of_injective_ringHom
    ((algebraMap K A).comp (algebraMap (ZMod p) K)).injective p
  let _ : Algebra (ZMod p) A := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : IsScalarTower (ZMod p) R A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 (ZMod p) K)
  have h₁ := lift_trdeg_add_eq (ZMod p) K A
  rw [trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero, hn, Cardinal.lift_natCast] at h₁
  have hA : Algebra.trdeg (ZMod p) A = n := Cardinal.lift_eq_natCast_iff.mp h₁.symm
  have h₂ := lift_trdeg_add_eq (ZMod p) R A
  rw [trdeg_eq_zero (R := R), Cardinal.lift_zero, add_zero, hA, Cardinal.lift_natCast] at h₂
  have hR : Algebra.trdeg (ZMod p) R = n := Cardinal.lift_eq_natCast_iff.mp h₂
  rw [divisorial_iff_rank (ZMod p) hn, divisorial_iff_rank (ZMod p) hR]
  simp only [rank_on_closure]

end Nyll.NeukirchUchida.Positive
