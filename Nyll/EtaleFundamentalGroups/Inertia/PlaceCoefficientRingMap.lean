module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Basic

/-! # The local coefficient map of places with equal order -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace EtaleFundamentalGroups.Inertia

/-- The original coefficient embedding restricts to the actual valuation
subrings whenever it preserves the normalized place order. -/
def placeCoefficientRingMap
    {k κ F E : Type*} [Field k] [Field κ] [Field F] [Field E]
    [Algebra k F] [Algebra κ E]
    (p : Place k F) (q : Place κ E) (f : F →+* E)
    (hord : ∀ x : F, q.ord (f x) = p.ord x) :
    p.toValuationSubring →+* q.toValuationSubring where
  toFun x := ⟨f x.val, by
    by_cases hz : f x.val = 0
    · rw [hz]
      exact q.toValuationSubring.zero_mem
    · exact q.mem_of_ord_nonneg hz
        ((p.ord_nonneg_of_mem x.property).trans (hord x.val).ge)⟩
  map_zero' := Subtype.ext (map_zero f)
  map_one' := Subtype.ext (map_one f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

/-- The same local coefficient map takes each element to its original field
image. It can therefore be used with the fixed common ambient embeddings. -/
theorem placeCoefficientRingMap_coe
    {k κ F E : Type*} [Field k] [Field κ] [Field F] [Field E]
    [Algebra k F] [Algebra κ E]
    (p : Place k F) (q : Place κ E) (f : F →+* E)
    (hord : ∀ x : F, q.ord (f x) = p.ord x) (x : p.toValuationSubring) :
    (placeCoefficientRingMap p q f hord x : E) = f (x : F) := rfl

/-- When the original whole-field embeddings use one ambient field, their
local coefficient map uses the same ambient embedding. -/
theorem placeCoefficientRingMap_ambientTower
    {k κ F E Ω : Type*} [Field k] [Field κ] [Field F] [Field E] [Field Ω]
    [Algebra k F] [Algebra κ E] [Algebra F E] [Algebra F Ω] [Algebra E Ω]
    [IsScalarTower F E Ω]
    (p : Place k F) (q : Place κ E)
    [Algebra p.toValuationSubring Ω] [Algebra q.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring F Ω] [IsScalarTower q.toValuationSubring E Ω]
    (hord : ∀ x : F, q.ord (algebraMap F E x) = p.ord x) :
    let : Algebra p.toValuationSubring q.toValuationSubring :=
      (placeCoefficientRingMap p q (algebraMap F E) hord).toAlgebra
    IsScalarTower p.toValuationSubring q.toValuationSubring Ω := by
  intro coefficients
  apply IsScalarTower.of_algebraMap_eq
  intro x
  let f := placeCoefficientRingMap p q (algebraMap F E) hord
  exact (IsScalarTower.algebraMap_apply p.toValuationSubring F Ω x).trans
    ((IsScalarTower.algebraMap_apply F E Ω x.val).trans
      (IsScalarTower.algebraMap_apply q.toValuationSubring E Ω (f x)).symm)

end EtaleFundamentalGroups.Inertia
