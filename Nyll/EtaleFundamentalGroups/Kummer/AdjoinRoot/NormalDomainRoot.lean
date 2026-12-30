/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.Obstructions.LocalDerivative
import StacksFrontier.RingTheory.Nagata.PthRoot
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Prime root polynomials over normal domains

A positive root polynomial of a prime element is irreducible over the
fraction field. The Stacks fraction-ring comparison embeds the integral
root chart in this extension, proving it is a domain in any dimension.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

/-- A positive root of a prime element over a normal domain gives a
domain, with the literal polynomial quotient as its underlying ring. -/
theorem isDomain_adjoinRoot_X_pow_sub_C_of_prime
    {V : Type*} [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
    {N : ℕ} (hN : 0 < N) (varpi : V) (hvarpi : Prime varpi) :
    IsDomain (AdjoinRoot (X ^ N - C varpi)) := by
  have hm := monic_X_pow_sub_C varpi hN.ne'
  exact Stacks.Nagata.PthRootDescent.isDomain_adjoinRoot_of_monic (K := FractionRing V) hm
    (hm.irreducible_iff_irreducible_map_fraction_map.mp
      (irreducible_X_pow_sub_C_of_prime hvarpi hN))

end EtaleFundamentalGroups.Kummer
