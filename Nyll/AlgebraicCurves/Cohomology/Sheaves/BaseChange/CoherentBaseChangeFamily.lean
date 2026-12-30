/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Affine models for a function of fibre dimensions -/

@[expose] public section

open AlgebraicGeometry

universe u

namespace CoherentBaseChange

variable {T : Scheme.{u}}

/-- The local compatibility condition for a proposed rank function. -/
abbrev TwoTermComplex.Realizes {U : T.Opens} (L : TwoTermComplex.{u, u} Γ(T, U))
    (aff : IsAffineOpen U) (rank : T → ℕ) : Prop :=
  ∀ t : U, rank t = L.fibreH0 (aff.primeIdealOf t)

/-- A function on the underlying space with a finite free witness on every affine open. -/
structure FibreH0Family (T : Scheme.{u}) where
  /-- The two-term complex over each affine open. -/
  G : ∀ U : T.Opens, IsAffineOpen U → TwoTermComplex.{u, u} Γ(T, U)
  /-- The dimension of zeroth cohomology at each point. -/
  h0 : T → ℕ
  /-- The affine complexes realize the specified fibre dimensions. -/
  hglue : ∀ U aff, TwoTermComplex.Realizes (T := T) (U := U) (G U aff) aff h0

/-- Construct the family pointwise on the affine atlas. -/
noncomputable def FibreH0Family.ofLocal (rank : T → ℕ)
    (models : ∀ (U : T.Opens) (aff : IsAffineOpen U),
      ∃ L : TwoTermComplex.{u, u} Γ(T, U), L.Realizes (T := T) (U := U) aff rank) :
    FibreH0Family T where
  G U aff := (models U aff).choose
  h0 := rank
  hglue U aff := (models U aff).choose_spec

end CoherentBaseChange
