/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.AbsoluteGaloisSolvableSlimness
public import Nyll.GaloisCohomology.Kummer.Concrete.PrimaryRootsDivisibility
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Toral Kummer-faithfulness and slim solvable Galois quotients
-/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- Toral Kummer-faithfulness means that in every finite extension, the intersection
of all positive-power subgroups of the unit group is trivial. -/
def IsTorallyKummerFaithful (K : Type u) [Field K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
    ∀ z : Lˣ, (∀ n : ℕ, 0 < n → ∃ y : Lˣ, y ^ n = z) → z = 1

/-- The primary roots of unity in each finite extension of a torally Kummer-faithful field
form a finite group. -/
theorem IsTorallyKummerFaithful.finite_primaryComponent
    {K : Type u} [Field K] (hK : IsTorallyKummerFaithful K)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (p : ℕ) [Fact p.Prime] :
    Finite (CommGroup.primaryComponent Lˣ p) :=
  KummerTheory.finite_primaryComponent_of_no_infinitely_divisible_units (hK L) p

/-- An ab-faithful torally Kummer-faithful field of
characteristic zero has slim finite-step solvable Galois quotients. -/
theorem torallyKummerFaithful_finiteStepSolvable_slim
    (K : Type u) [Field K] [CharZero K]
    (hK : IsTorallyKummerFaithful K)
    (hG : IsAbFaithful Gal(AlgebraicClosure K/K)) :
    ∀ m : ℕ, 2 ≤ m →
      IsSlim (MaxSolvQuot Gal(AlgebraicClosure K/K) m) := by
  apply absoluteGalois_finiteStepSolvable_slim_of_roots_and_artinSchreier K hG
  · intro L hL p hp _hne
    have : FiniteDimensional K L := hL
    have : Fact p.Prime := ⟨hp⟩
    exact hK.finite_primaryComponent L p
  · intro hchar
    exact (hchar ringChar.eq_zero).elim

end AbFaithfulness
