/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.KrullDimension.IntegralExtension

import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.KummerAlgebra
import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.Basic
public import Nyll.SchemeTheory.LocalGeometry.HeightTwo.RegularParameters
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.RegularSystem

/-!
# Rooting a prime regular divisor in dimension two

Stacks extends the prescribed divisor to a regular parameter pair.
Rooting its first parameter preserves the dimension and regularity.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open IsLocalRing
open Polynomial
open RingTheory.Sequence

universe u

/-- A prime divisor with regular quotient extends to a regular parameter pair
in dimension two. -/
theorem exists_regular_pair_of_prime_regular_quotient_dimension_two
    {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    {p : R} (hp : Prime p)
    (hquot : IsRegularLocalRing (R ⧸ Ideal.span ({p} : Set R)))
    (hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞)) :
    ∃ z : R, IsRegular R [p, z] ∧
      Ideal.ofList [p, z] = maximalIdeal R := by
  have hpMem : p ∈ maximalIdeal R := by
    rw [mem_maximalIdeal]
    exact hp.not_isUnit
  have hpRegular : IsSMulRegular R p := by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro a ha
    have hpa : p * a = 0 := by
      simpa only [smul_eq_mul] using ha
    exact (mul_eq_zero.mp hpa).resolve_left hp.ne_zero
  exact EtaleFundamentalGroups.exists_regular_pair_of_regular_hypersurface hquot
    (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hpRegular hpMem) hdim

/-- Rooting a prime divisor with regular quotient in dimension two produces
another two-dimensional regular local domain.  The new root is prime, and
its quotient is again a regular local domain. -/
theorem heightTwoPrimeRootCover_geometry
    {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    {n : ℕ} (hn : 0 < n) {p : R} (hp : Prime p)
    (hquot : IsRegularLocalRing (R ⧸ Ideal.span ({p} : Set R)))
    (hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞)) :
    let f : R[X] := X ^ n - C p
    let B := AdjoinRoot f
    IsRegularLocalRing B ∧ IsDomain B ∧
      ringKrullDim B = ((2 : ℕ∞) : WithBot ℕ∞) ∧
      Prime (AdjoinRoot.root f) ∧
      IsDomain (B ⧸ Ideal.span ({AdjoinRoot.root f} : Set B)) ∧
      IsRegularLocalRing
        (B ⧸ Ideal.span ({AdjoinRoot.root f} : Set B)) := by
  dsimp only
  let f : R[X] := X ^ n - C p
  let B := AdjoinRoot f
  let : NeZero n := ⟨hn.ne'⟩
  have hpMem : p ∈ maximalIdeal R := (mem_maximalIdeal p).mpr hp.not_isUnit
  let : IsRegularLocalRing B :=
    AlgebraicGeometry.Abhyankar.isRegularLocalRing R n hpMem hp.ne_zero hquot
  let : Module.Finite R B :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ p _ ⟨hn.ne'⟩
  let : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  let : Module.FaithfullyFlat R B := faithfullyFlat_adjoinRoot_X_pow_sub_C hn p
  have hdimB := (Algebra.IsIntegral.ringKrullDim_eq R B).symm.trans hdim
  let : IsRegularLocalRing (R ⧸ Ideal.span {p}) := hquot
  let : IsRegularLocalRing (B ⧸ Ideal.span {AdjoinRoot.root f}) :=
    IsRegularLocalRing.of_ringEquiv (AlgebraicGeometry.Abhyankar.quotRootEquiv R p n).symm
  exact ⟨inferInstance, IsRegularLocalRing.isDomain B, hdimB,
    prime_adjoinRoot_root_of_prime hn hp, IsRegularLocalRing.isDomain _, inferInstance⟩

end EtaleFundamentalGroups.Kummer

end
