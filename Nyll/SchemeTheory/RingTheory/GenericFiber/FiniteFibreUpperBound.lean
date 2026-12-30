/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibrePolynomial
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreSeparation
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreSimpleRoots

/-! # Upper bound for the number of points in a finite fibre over a normal base -/

public section

namespace Algebra.FiniteFibre

open Polynomial

variable {K A B I : Type*} [Field K] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra K A] [Algebra K B] {q : A →ₐ[K] K}

theorem eval_specialization (x : Points B q K) (b : B) :
    eval (x.val b) ((minpoly A b).map q.toRingHom) = 0 := by
  have h := aeval_specialization q x b
  rw [coe_aeval_eq_eval] at h
  exact h

theorem value_injective {x : I → Points B q K} (hx : Function.Injective x) :
    Function.Injective (fun i => (x i).val) :=
  fun _ _ h => hx (Subtype.ext h)

theorem count_values [Fintype I] (x : I → Points B q K) (b : B)
    (hb : Function.Injective fun i => (x i).val b) (hi : _root_.IsIntegral A b) :
    Fintype.card I ≤ ((minpoly A b).map q.toRingHom).natDegree := by
  classical
  let s := Finset.univ.image fun i => (x i).val b
  have hc : s.card = Fintype.card I := Finset.card_image_of_injective _ hb
  rw [← hc]
  apply card_le_natDegree ((minpoly.monic hi).map _)
  intro t ht
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
  exact eval_specialization (x i) b

variable (L E : Type*) [Field L] [Field E] [Algebra A L] [IsFractionRing A L]
  [Algebra A E] [Algebra B E] [Algebra L E] [IsScalarTower A L E] [IsScalarTower A B E]
  [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [Module.Finite A B] [Module.Finite L E]

/-- The generic degree bounds every finite set of distinct points, without a flatness
assumption. -/
theorem card_le [Infinite K] [Finite I] (x : I → Points B q K) (hx : Function.Injective x) :
    Nat.card I ≤ Module.finrank L E := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨b, hb⟩ := exists_separating (fun i => (x i).val) (value_injective hx)
  rw [Nat.card_eq_fintype_card]
  exact (count_values x b hb (_root_.IsIntegral.of_finite A b)).trans
    (specialization_bound L E q b)

end Algebra.FiniteFibre
