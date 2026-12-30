/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafAffSESConnectingHom
public import Nyll.SchemeTheory.HomologicalAlgebra.FiniteDimensionalExactSequences
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar

/-! # Euler additivity from the connecting maps on the ordered cover -/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

section

variable {k : Type u} [Field k] {V : Scheme.{u}} {π : V ⟶ Spec (.of k)}
  (K : V.OrderedAffineCover) {F G H : OModulePresheaf π}

theorem finite_cohomologyTerm (h : F.CechFinite K) : ∀ i, Module.Finite k (F.cohomologyTerm K i)
  | 0 => h.1
  | i + 1 => h.2 i

variable [IsSeparated π]

/-- The induced cohomology map in each degree. -/
def AffHom.cohomologyMap (φ : AffHom F G) :
    ∀ i, F.cohomologyTerm K i →ₗ[k] G.cohomologyTerm K i
  | 0 => φ.H0Map K
  | i + 1 => φ.HSuccMap K i

/-- Connecting maps in the long exact sequence. -/
def AffSES.connect (S : AffSES F G H) :
    ∀ i, H.cohomologyTerm K i →ₗ[k] F.cohomologyTerm K (i + 1)
  | 0 => (LES.sequence K S).deltaZ 0
  | i + 1 => (LES.sequence K S).delta i

end

theorem eulerChar_eq_add_of_affSES
    {k : Type u} [Field k] {V : Scheme.{u}} {π : V ⟶ Spec (.of k)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)
    (h₁ : F₁.CechFinite K) (h₂ : F₂.CechFinite K) (h₃ : F₃.CechFinite K) :
    F₂.eulerChar K = F₁.eulerChar K + F₃.eulerChar K := by
  let T := LES.sequence K S
  let f := S.inc.cohomologyMap K
  let g := S.proj.cohomologyMap K
  let δ := S.connect K
  have mid : ∀ i, Function.Exact (f i) (g i) := by
    intro i
    cases i with
    | zero => exact T.exactZ 0
    | succ i => exact T.exactH i
  have right : ∀ i, Function.Exact (g i) (δ i) := by
    intro i
    cases i with
    | zero => exact T.before 0
    | succ i => exact T.exactBefore i
  have left : ∀ i, Function.Exact (δ i) (f (i + 1)) := by
    intro i
    cases i with
    | zero => exact T.after 0
    | succ i => exact T.exactAfter i
  have := finite_cohomologyTerm K h₁
  have := finite_cohomologyTerm K h₂
  have := finite_cohomologyTerm K h₃
  let N := Fintype.card K.ι + 1
  have zero : Subsingleton (F₁.cohomologyTerm K N) :=
    F₁.subsingleton_HSucc_of_card_le K (i := Fintype.card K.ι) (Nat.le_succ _)
  have sum := LinearMap.sum_neg_one_pow_mul_finrank_eq_zero_of_exact (k := k)
    (fun i => ↥(F₁.cohomologyTerm K i)) (fun i => ↥(F₂.cohomologyTerm K i))
    (fun i => ↥(F₃.cohomologyTerm K i)) f g δ (T.injZ 0) mid right left N zero
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at sum
  have le : Fintype.card K.ι ≤ N := Nat.le_succ _
  rw [F₁.eulerChar_eq_sum_range_of_card_le K le, F₂.eulerChar_eq_sum_range_of_card_le K le,
    F₃.eulerChar_eq_sum_range_of_card_le K le]
  unfold cechFinrank
  omega

end AlgebraicGeometry.OModulePresheaf
