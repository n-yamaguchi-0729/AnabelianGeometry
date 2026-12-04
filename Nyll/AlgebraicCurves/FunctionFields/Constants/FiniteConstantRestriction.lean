/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.Finiteness.Basic

/-! # Restriction of a rational parameter along finite constants -/

@[expose] public section

noncomputable section

namespace FunctionField

universe u₀ u₁ u₂

open scoped RatFunc
attribute [local instance] Polynomial.algebra

variable (k : Type u₀) (E : Type u₁) (K : Type u₂)
  [Field k] [Field E] [Field K] [Algebra k E] [FiniteDimensional k E]
  [Algebra k K] [Algebra E K] [IsScalarTower k E K]
  [Algebra (RatFunc E) K] [IsScalarTower E (RatFunc E) K] [_root_.FunctionField E K]

/-- Restricting a finite field of constants retains the original rational
parameter. Its coefficient inclusion supplies both the scalar tower and
finite rational-function-field presentation over the smaller field. -/
def finiteConstantRestrictionRatFuncAlgebra :
    {a : Algebra (RatFunc k) K //
      let _ : Algebra (RatFunc k) K := a
      IsScalarTower k (RatFunc k) K ∧ _root_.FunctionField k K} := by
  have hfinite : FiniteDimensional (RatFunc k) (RatFunc E) := by
    apply Module.finite_of_finrank_pos
    rw [RatFunc.finrank_ratFunc_ratFunc k E]
    exact Module.finrank_pos
  refine ⟨((algebraMap (RatFunc E) K).comp
    (algebraMap (RatFunc k) (RatFunc E))).toAlgebra, ?_⟩
  intro coefficientAlgebra
  let : SMul (RatFunc k) (RatFunc E) :=
    (inferInstance : Algebra (RatFunc k) (RatFunc E)).toSMul
  have hRRE : IsScalarTower (RatFunc k) (RatFunc E) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hkRK : IsScalarTower k (RatFunc k) K :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap k K x =
        algebraMap (RatFunc E) K
          (algebraMap (RatFunc k) (RatFunc E) (algebraMap k (RatFunc k) x))
      rw [← IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc E),
        IsScalarTower.algebraMap_apply k E (RatFunc E),
        ← IsScalarTower.algebraMap_apply E (RatFunc E) K,
        ← IsScalarTower.algebraMap_apply k E K]
  exact ⟨hkRK, Module.Finite.trans (RatFunc E) K⟩

end FunctionField
