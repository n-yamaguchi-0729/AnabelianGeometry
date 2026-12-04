/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.InertiaConjugation
public import Nyll.ValuedFieldTheory.Valuation.Henselian.RingEquiv
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Decomposition over a Henselian valuation domain -/

@[expose] public section

noncomputable section

namespace ValuationSubring

/-- An actual local map from a Henselian valuation domain into an algebraic
extension valuation ring makes the decomposition group the full Galois group. -/
theorem decompositionSubgroup_eq_top_of_local_valuationRing
    {R E K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Field E] [Field K]
    [Algebra R E] [IsFractionRing R E] [Algebra E K] [Algebra.IsAlgebraic E K]
    [Algebra R K] [IsScalarTower R E K]
    (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)] :
    V.decompositionSubgroup E = ⊤ := by
  let j : E →+* K := algebraMap E K
  let W : ValuationSubring E := V.comap j
  let f : R →+* W := (algebraMap R E).codRestrict W.toSubring (by
    intro a
    change j (algebraMap R E a) ∈ V
    rw [show j (algebraMap R E a) = algebraMap R K a from
      (IsScalarTower.algebraMap_apply R E K a).symm, IsScalarTower.algebraMap_apply R V K]
    exact (algebraMap R V a).property)
  let q : W →+* V := (j.comp W.subtype).codRestrict V.toSubring (fun a => a.property)
  have hqf : q.comp f = algebraMap R V := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change algebraMap E K (algebraMap R E a) = algebraMap V K (algebraMap R V a)
    rw [← IsScalarTower.algebraMap_apply R E K, ← IsScalarTower.algebraMap_apply R V K]
  have : IsLocalHom (q.comp f) := by rw [hqf]; infer_instance
  have : IsLocalHom f := isLocalHom_of_comp f q
  have hRange := bijective_rangeRestrict_comp_of_valuationRing f W.subtype rfl
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact IsFractionRing.injective R E (congrArg (fun z : W => (z : E)) hab)
    · intro z
      obtain ⟨a, ha⟩ := hRange.surjective (W.subtype.rangeRestrict z)
      exact ⟨a, Subtype.ext (congrArg (fun y : W.subtype.range => (y : E)) ha)⟩
  let e : R ≃+* W := RingEquiv.ofBijective f hf
  let : HenselianRing W (IsLocalRing.maximalIdeal W) :=
    ValuationTheory.Henselian.henselianRing_maximalIdeal_of_ringEquiv e
  let : W.valuation.HasExtension V.valuation := by
    apply _root_.Valuation.HasExtension.ofComapInteger
    ext a
    change V.valuation (j a) ≤ 1 ↔ W.valuation a ≤ 1
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]
    rfl
  exact decompositionSubgroup_eq_top_of_henselianRing W V

/-- Every coefficient automorphism gives the original conjugation
on inertia over a local Henselian valuation domain. -/
theorem exists_inertiaAut_conjugate_of_local_valuationRing
    {R E K : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [Field E] [Field K]
    [Algebra R E] [IsFractionRing R E] [Algebra E K] [Algebra.IsAlgebraic E K]
    [Algebra R K] [IsScalarTower R E K]
    (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)] (δ : Gal(K/E)) :
    ∃ f : MulAut (V.inertiaSubgroup E), ∀ d : V.inertiaSubgroup E,
      (f d).val.val = δ * d.val.val * δ⁻¹ := by
  have hD := decompositionSubgroup_eq_top_of_local_valuationRing (R := R) (E := E) V
  have hδ : δ ∈ V.decompositionSubgroup E := hD.symm ▸ Subgroup.mem_top δ
  exact V.exists_inertiaAut_conjugate δ hδ

end ValuationSubring
