/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Generators
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.GaloisAlgebra.Generators

/-!
# Uniform generation for Galois extensions of a rational function field

The only ramification hypothesis is étaleness of the normalization
after inverting the fixed polynomial. The bound also applies to a group
identified with the opposite Galois group.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial

variable {K L E : Type*} [Field K] [Field L] [Field E] [IsAlgClosed K] [Algebra K ℂ]
  [Algebra K[X] L] [IsFractionRing K[X] L] [Algebra L E] [Algebra K[X] E]
  [IsScalarTower K[X] L E] [FiniteDimensional L E] [IsGalois L E]

/-- The Galois group of a cover of the punctured line has a generating
set bounded in size by a function of the punctures alone. -/
theorem exists_generators_of_etale_functionField (r : K[X]) (hr : r ≠ 0)
    (het : RingHom.Etale (R := Localization.Away r)
      (S := Localization.Away (algebraMap K[X] (integralClosure K[X] E) r))
      (Localization.awayMap (algebraMap K[X] (integralClosure K[X] E)) r)) :
    ∃ t : Finset Gal(E/L), t.card ≤ (4 ^ (r.rootSet ℂ).ncard) ^ 2 ∧
      Subgroup.closure (t : Set Gal(E/L)) = ⊤ := by
  apply exists_generators_of_etale_normalization _ het
  intro B _ _ _ _ _ _ _ G _ _ _ _ _ hi
  exact exists_generators_of_etale_away G hi r hr

/-- Transport a bound on the number of generators through an
anti-isomorphism. -/
theorem exists_generators_of_op_equiv {G H : Type*} [Group G] [Group H]
    (e : Gᵐᵒᵖ ≃* H) {d : ℕ}
    (h : ∃ t : Finset H, t.card ≤ d ∧ Subgroup.closure (t : Set H) = ⊤) :
    ∃ t : Finset G, t.card ≤ d ∧ Subgroup.closure (t : Set G) = ⊤ := by
  obtain ⟨t, ht, hgen⟩ := h
  let f := e.symm.trans (MulEquiv.inv' G).symm
  refine ⟨t.map f.toEquiv.toEmbedding, by rwa [Finset.card_map], ?_⟩
  rw [Finset.coe_map]
  change Subgroup.closure (f.toMonoidHom '' (t : Set H)) = ⊤
  rw [← MonoidHom.map_closure, hgen]
  exact Subgroup.map_top_of_surjective _ f.surjective

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
