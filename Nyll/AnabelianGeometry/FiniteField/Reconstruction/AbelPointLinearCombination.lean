/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ProperPointAddition
public import Mathlib.Algebra.BigOperators.Pi

/-! # Integral linear combinations of maps realized on rational points -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace AnabelianGeometry.FiniteField

universe u

variable {K : Type u} [Field K] {T J : Scheme.{u}} {t : T ⟶ Spec (.of K)}
  {j : J ⟶ Spec (.of K)} {X A : Type*}
  (q : X → SchemeHomOver (𝟙 (Spec (.of K))) t)
  (e : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)

/-- Realization of a point map by a single morphism over the base field. -/
def RealizesPointMap (f : X → A) : Prop :=
  ∃ g : T ⟶ J, g ≫ j = t ∧ ∀ x, (e (f x)).val = (q x).val ≫ g

/-- A constant point map factors through the base. -/
theorem realizesPointMap_const (a : A) : RealizesPointMap q e (fun _ => a) := by
  refine ⟨t ≫ (e a).val, by rw [Category.assoc, (e a).property, Category.comp_id], ?_⟩
  intro x
  rw [← Category.assoc, (q x).property, Category.id_comp]

variable [AddCommGroup A]

/-- Maps realized on points form a subgroup when addition and inversion
on the point coordinates are induced by morphisms. -/
def pointMapSubgroup (add : pullback j j ⟶ J) (neg : J ⟶ J)
    (hadd : add ≫ j = pullback.fst j j ≫ j) (hneg : neg ≫ j = j)
    (hAdd : ∀ a b : A, (e (a + b)).val =
      pullback.lift (e a).val (e b).val ((e a).property.trans (e b).property.symm) ≫ add)
    (hNeg : ∀ a : A, (e (-a)).val = (e a).val ≫ neg) : AddSubgroup (X → A) where
  carrier := {f | RealizesPointMap q e f}
  zero_mem' := realizesPointMap_const q e 0
  add_mem' := by
    rintro f g ⟨a, ha, hf⟩ ⟨b, hb, hg⟩
    let v := pullback.lift a b (ha.trans hb.symm)
    refine ⟨v ≫ add, ?_, fun x => ?_⟩
    · unfold v
      rw [Category.assoc, hadd, pullback.lift_fst_assoc, ha]
    · rw [Pi.add_apply, hAdd, ← Category.assoc]
      congr 1
      unfold v
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hf]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hg]
  neg_mem' := by
    rintro f ⟨a, ha, hf⟩
    refine ⟨a ≫ neg, by rw [Category.assoc, hneg, ha], fun x => ?_⟩
    rw [Pi.neg_apply, hNeg, hf, Category.assoc]

/-- A single integral row applied to point maps is itself induced by a morphism. -/
theorem realizesPointMap_sum (add : pullback j j ⟶ J) (neg : J ⟶ J)
    (hadd : add ≫ j = pullback.fst j j ≫ j) (hneg : neg ≫ j = j)
    (hAdd : ∀ a b : A, (e (a + b)).val =
      pullback.lift (e a).val (e b).val ((e a).property.trans (e b).property.symm) ≫ add)
    (hNeg : ∀ a : A, (e (-a)).val = (e a).val ≫ neg)
    {I : Type*} [Fintype I] (c : I → ℤ) (f : I → X → A)
    (hf : ∀ i, RealizesPointMap q e (f i)) :
    RealizesPointMap q e (fun x => ∑ i, c i • f i x) := by
  let H := pointMapSubgroup q e add neg hadd hneg hAdd hNeg
  have hm (i : I) : f i ∈ H := hf i
  have h : ∑ i, c i • f i ∈ H := H.sum_mem fun i _ => H.zsmul_mem (hm i) (c i)
  have he : (fun x => ∑ i, c i • f i x) = ∑ i, c i • f i := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [he]
  exact h

end AnabelianGeometry.FiniteField
