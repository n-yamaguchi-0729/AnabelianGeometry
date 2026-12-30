/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain
public import Mathlib.Data.ENat.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE

/-!
# One-dimensional regular local rings are DVRs

Stacks 00PD identifies the DVR condition with regularity in dimension
one. The result uses the domain proof supplied by regularity.
-/

@[expose] public section

namespace SchemeTheory

universe u

/-- A regular local ring of dimension one is a DVR, with its domain
structure derived from regularity and retained in the conclusion. -/
theorem isDiscreteValuationRing_of_isRegularLocalRing_dimension_one
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = (1 : WithBot ℕ∞)) :
    let : IsDomain R := IsRegularLocalRing.isDomain R
    IsDiscreteValuationRing R := by
  intro hdomain
  have h : IsRegularLocalRing R ∧ ringKrullDim R = 1 := ⟨inferInstance, hdim⟩
  obtain ⟨_, hdvr⟩ := ((isDiscreteValuationRing_tfae R).out 3 1).mp h
  exact hdvr

end SchemeTheory
