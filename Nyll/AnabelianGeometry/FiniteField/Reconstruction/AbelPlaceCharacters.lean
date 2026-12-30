/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Filter.Finite
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenericCharacters

/-! # Characters on affine charts of a curve -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter Divisor

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]

/-- A common domain of regularity for finitely many rational functions. -/
def chart (S : Finset F) : Set (Place K F) :=
  {P | ∀ f ∈ S, f ∈ P.toValuationSubring}

theorem chart_regular (S : Finset F) (P : chart K S)
    (f : Algebra.adjoin K (S : Set F)) : f.val ∈ P.val.toValuationSubring := by
  let A : Subalgebra K F :=
    { P.val.toValuationSubring.toSubring.toSubsemiring with
      algebraMap_mem' := P.val.algebraMap_mem' }
  have h : Algebra.adjoin K (S : Set F) ≤ A := Algebra.adjoin_le fun _ hf => P.property _ hf
  exact h f.property

variable [IsCurveOver K F]

theorem eventually_chart (S : Finset F) : ∀ᶠ P in cofinite, P ∈ chart K S := by
  change ∀ᶠ P : Place K F in cofinite, ∀ f ∈ S, f ∈ P.toValuationSubring
  apply S.eventually_all.mpr
  intro f _
  filter_upwards [(divOf (K := K) f).support.eventually_cofinite_notMem] with P hp
  apply P.mem_toValuationSubring_of_ord_nonneg
  rw [← divOf_coeff (K := K), Finsupp.notMem_support_iff.mp hp]

variable [IsAlgClosed K]

theorem rational (P : Place K F) : P.IsRational :=
  P.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed P)

/-- Evaluation on the chart defines a character of its affine coordinate algebra. -/
noncomputable def character (S : Finset F) (P : chart K S) :
    Algebra.adjoin K (S : Set F) →ₐ[K] K where
  toFun f := P.val.evalAt f.val
  map_zero' := by
    change P.val.evalAt (0 : F) = 0
    simpa only [map_zero] using P.val.evalAt_algebraMap 0
  map_one' := P.val.evalAt_one
  map_add' f g := P.val.evalAt_add_of_mem (rational K P.val)
    (chart_regular K S P f) (chart_regular K S P g)
  map_mul' f g := P.val.evalAt_mul (rational K P.val)
    (chart_regular K S P f) (chart_regular K S P g)
  commutes' := fun c => P.val.evalAt_algebraMap c

theorem character_apply (S : Finset F) (P : chart K S) (f : Algebra.adjoin K (S : Set F)) :
    character K S P f = P.val.evalAt f.val := rfl

theorem character_generic (S : Finset F) : Generic (character K S) cofinite := by
  intro f P hp
  have hn : f.val ≠ 0 := fun h => hp (by rw [show f = 0 from Subtype.ext h, map_zero])
  have hi : Function.Injective (Subtype.val : chart K S → Place K F) := Subtype.val_injective
  filter_upwards [hi.tendsto_cofinite.eventually
    (divOf (K := K) f.val).support.eventually_cofinite_notMem] with Q hQ
  apply Q.val.evalAt_ne_zero (rational K Q.val) hn
  exact (divOf_coeff f.val Q.val).symm.trans (Finsupp.notMem_support_iff.mp hQ)

end AlgebraicCurve.Constructible
