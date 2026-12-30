/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianSeparableClosureTopology

/-! # Compatible automorphisms on a fixed closure of the completed field -/

@[expose] public section

noncomputable section

namespace ValuationTheory.DiscreteValuationField.HenselianDVF

/-- A compatible pair of automorphisms on a separable closure and on the
completed field has a compatible action on the fixed closure of the completed
field. The coefficient embedding is chosen once, independently of the pair. -/
theorem exists_completionClosure_ringEquiv_of_compatible
    {K L Z : Type*} [Field K] [Field L] [Field Z] (W : HenselianDVF K)
    [Algebra K L] [IsSepClosure K L]
    [Algebra W.valuation.Completion Z] [Module.IsTorsionFree W.valuation.Completion Z]
    [IsAlgClosure W.valuation.Completion Z]
    [IsSepClosure W.valuation.Completion Z] [Algebra K Z]
    [IsScalarTower K W.valuation.Completion Z]
    (i : L →ₐ[K] Z) (r : K ≃+* K) (σ : L ≃+* L)
    (τ : W.valuation.Completion ≃+* W.valuation.Completion)
    (hσ : ∀ x, σ (algebraMap K L x) = algebraMap K L (r x))
    (hτ : ∀ x, τ (algebraMap K W.valuation.Completion x) =
      algebraMap K W.valuation.Completion (r x)) :
    ∃ a : Z ≃+* Z, (∀ x, a (algebraMap W.valuation.Completion Z x) =
      algebraMap W.valuation.Completion Z (τ x)) ∧ ∀ z, a (i z) = i (σ z) := by
  let E := W.valuation.Completion
  let b := IsAlgClosure.equivOfEquiv Z Z τ
  have hb (x : E) : b (algebraMap E Z x) = algebraMap E Z (τ x) :=
    IsAlgClosure.equivOfEquiv_algebraMap Z Z τ x
  have hbase (x : K) : b (algebraMap K Z x) = algebraMap K Z (r x) :=
    calc
      _ = b (algebraMap E Z (algebraMap K E x)) :=
        congrArg b (IsScalarTower.algebraMap_apply K E Z x)
      _ = algebraMap E Z (τ (algebraMap K E x)) := hb _
      _ = algebraMap E Z (algebraMap K E (r x)) := congrArg (algebraMap E Z) (hτ x)
      _ = _ := (IsScalarTower.algebraMap_apply K E Z _).symm
  let j : L →ₐ[K] Z :=
    { toRingHom := b.symm.toRingHom.comp (i.toRingHom.comp σ.toRingHom)
      commutes' := fun x => by
        apply b.injective
        change b (b.symm (i (σ (algebraMap K L x)))) = b (algebraMap K Z x)
        rw [b.apply_symm_apply, hσ, i.commutes, hbase] }
  let : Algebra L Z := i.toRingHom.toAlgebra
  let : IsScalarTower K L Z := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let : IsSepClosed L := IsSepClosure.sep_closed K
  let : IsSepClosed Z := IsSepClosure.sep_closed E
  let : IsGalois K L := IsSepClosure.isGalois (k := K) (K := L)
  let β := j.restrictNormal' L
  have hβ (z : L) : i (β z) = j z := j.restrictNormal_commutes L z
  let c := W.separableClosureAutContinuousEquiv i β
  refine ⟨c.toRingEquiv.trans b, ?_, ?_⟩
  · intro x
    change b (c (algebraMap E Z x)) = _
    rw [c.commutes, hb]
  · intro z
    change b (c (i z)) = i (σ z)
    rw [show c (i z) = i (β z) from W.separableClosureAutContinuousEquiv_apply i β z, hβ]
    exact b.apply_symm_apply (i (σ z))

end ValuationTheory.DiscreteValuationField.HenselianDVF
