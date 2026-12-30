/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Ideal.Height
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

/-! # Residue fields of prime divisors -/

public section

universe u v w

open Stacks.Spectrum.LocalDimensionFormula

namespace Ideal

variable {k : Type u} {C : Type v} {E : Type w}
    [Field k] [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]
    [Field E] [Algebra k E] [Algebra C E] [IsScalarTower k C E] [IsFractionRing C E]

/-- The residue field at a codimension-one point of an affine variety has
transcendence degree one less than its function field. -/
theorem trdeg_residueField_of_height_eq_one (P : Ideal C) [P.IsPrime] (hP : P.height = 1)
    {d : ℕ} (hd : Algebra.trdeg k E = ↑(d + 1)) : Algebra.trdeg k P.ResidueField = d := by
  have : IsDomain (C ⧸ P) := Quotient.isDomain P
  have h := ringKrullDim_eq_height_add_ringKrullDim_quotient k C P
  rw [(ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, v, w, v}
      k C E).1, hd, Cardinal.toENat_nat, Nat.cast_succ, hP,
    (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, v, v, v}
      k (C ⧸ P) P.ResidueField).1, ← WithBot.coe_add, add_comm (1 : ℕ∞)] at h
  exact Cardinal.toENat_eq_natCast.mp
    (ENat.add_left_injective_of_ne_top ENat.one_ne_top (WithBot.coe_injective h.symm))

end Ideal
