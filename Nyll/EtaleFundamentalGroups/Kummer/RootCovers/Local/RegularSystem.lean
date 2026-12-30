/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Regularity
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# A regular system under one local Kummer root

Adjoining a positive root of the first member of a regular system replaces
that member by the new root.  The resulting list is again a regular system
generating the maximal ideal.  Consequently the root cover is a domain and
every member of the replacement system is prime.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open IsLocalRing
open RingTheory.Sequence

universe u

/-- A positive local Kummer root replaces the first member of a regular
system, preserving regularity and generation of the maximal ideal.  All
domain and primality conclusions are produced from the source system. -/
theorem localRootCover_regularSystem_geometry
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} (hn : 0 < n) {a : R} {rs : List R}
    (hreg : IsRegular R (a :: rs))
    (hgen : Ideal.ofList (a :: rs) = maximalIdeal R) :
    let B := AdjoinRoot (X ^ n - C a)
    let bs := localRootCoverParameterList R n a rs
    let _ : IsLocalRing B := isLocalRing_adjoinRoot_X_pow_sub_C hn (by
      rw [← hgen]
      exact Ideal.subset_span List.mem_cons_self)
    IsNoetherianRing B ∧ IsDomain B ∧
      IsRegular B bs ∧ Ideal.ofList bs = maximalIdeal B ∧
      ∀ p ∈ bs, Prime p := by
  intro B bs localB
  have : IsRegularLocalRing B :=
    isRegularLocalRing_adjoinRoot_X_pow_sub_C_of_regular_parameters hn hreg hgen
  have hgenB : Ideal.ofList bs = maximalIdeal B :=
    ideal_ofList_localRootCoverParameterList_eq_maximalIdeal hn hgen
  have hregB : IsRegular B bs :=
    isRegular_of_generators_of_dimension_length bs hgenB
      (localRootCoverParameterList_length_eq_ringKrullDim hn hreg hgen)
  refine ⟨inferInstance, IsRegularLocalRing.isDomain B, hregB, hgenB, ?_⟩
  intro p hp
  exact prime_of_mem_regularSystem hregB hgenB hp

end EtaleFundamentalGroups.Kummer

end
