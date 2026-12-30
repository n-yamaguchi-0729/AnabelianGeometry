/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreUpperBound

/-! # Maximal point count forces the tangent spaces of the fibre to vanish -/

@[expose] public section

namespace Algebra.FiniteFibre

open Polynomial

variable {K A B I : Type*} [Field K] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra K A] [Algebra K B] {q : A →ₐ[K] K}

/-- The geometric tangent space to the fibre, expressed by the lifting property. -/
abbrev Lifts (x : Points B q K) :=
  {f : Points B q (DualNumber K) // (TrivSqZeroExt.fstHom K K K).comp f.val = x.val}

variable (L E : Type*) [Field L] [Field E] [Algebra A L] [IsFractionRing A L]
  [Algebra A E] [Algebra B E] [Algebra L E] [IsScalarTower A L E] [IsScalarTower A B E]
  [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [Module.Finite A B] [Module.Finite L E]

private theorem lift_at_separator [Fintype I] (x : I → Points B q K)
    (hd : Module.finrank L E ≤ Fintype.card I) (i : I) (f : Lifts (x i)) (b : B)
    (hb : Function.Injective fun j => (x j).val b) :
    f.val.val b = algebraMap K (DualNumber K) ((x i).val b) := by
  classical
  let s := Finset.univ.image fun j => (x j).val b
  have hc : s.card = Fintype.card I := Finset.card_image_of_injective _ hb
  have he : (f.val.val b).fst = (x i).val b := DFunLike.congr_fun f.property b
  have hdeg := (specialization_bound L E q b).trans (hd.trans_eq hc.symm)
  have hi : _root_.IsIntegral A b := _root_.IsIntegral.of_finite A b
  rw [← he]
  refine dual_eq_of_full_roots ((minpoly.monic hi).map q.toRingHom) ?_ hdeg _ ?_
    (aeval_specialization q f.val b)
  · intro t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
    exact eval_specialization (x j) b
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he.symm⟩

/-- If the generic degree is attained, even an infinitesimal deformation in the fibre
would contradict separation at one coordinate. -/
theorem subsingleton_lifts_of_le_card [Infinite K] [Finite I]
    (x : I → Points B q K) (hx : Function.Injective x)
    (hd : Module.finrank L E ≤ Nat.card I) (i : I) : Subsingleton (Lifts (x i)) := by
  let : Fintype I := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at hd
  constructor
  intro f g
  apply Subtype.ext
  apply Subtype.ext
  let U := LinearMap.ker (f.val.val.toLinearMap - g.val.val.toLinearMap)
  by_contra hn
  have hu : U ≠ ⊤ := by
    intro h
    apply hn
    apply AlgHom.ext
    intro b
    have hm : b ∈ U := h.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (show f.val.val b - g.val.val b = 0 from LinearMap.mem_ker.mp hm)
  obtain ⟨b, hb, hU⟩ := exists_separating_notMem _ (value_injective hx) U hu
  have hf := lift_at_separator L E x hd i f b hb
  have hg := lift_at_separator L E x hd i g b hb
  exact hU (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf.trans hg.symm)))

end Algebra.FiniteFibre
