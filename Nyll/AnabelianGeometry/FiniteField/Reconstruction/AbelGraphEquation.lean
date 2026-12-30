/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelParameterVelocity
import Mathlib.Tactic.Ring

/-! # The affine equation of a graph in the first-order thickening -/

public section

namespace AlgebraicGeometry.RelPicard

universe u

variable {K A B : Type u} [Field K] [CommRing A] [Algebra K A] [CommRing B]
  {π : A →ₐ[K] K} {t : A}

/-- The value of the parameter is exactly its velocity times ε. -/
theorem dual_parameter_value (h : RingHom.ker π.toRingHom = Ideal.span {t}) (x : AffineLifts π) :
    x.val t = DualNumber.eps * x.val (algebraMap K A (x.val t).snd) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, x.property, parameter_vanishes h, DualNumber.fst_eps, zero_mul]
  · rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, zero_add,
      one_mul, x.property, π.commutes, Algebra.algebraMap_self_apply]

private theorem factor_equation (d a v b w : B) :
    a * b + d * w = (a - d * v) * b + d * (w + v * b) := by
  ring

private theorem factor_infinitesimal (d a v b : B) (hd : d * d = 0) :
    d * (a * b) = (a - d * v) * (d * b) := by
  rw [sub_mul, mul_mul_mul_comm d v d b, hd, zero_mul, sub_zero, mul_left_comm]

/-- A graph over the dual numbers is cut out by t − εv. Only the split expansion
and the original principal ideal are needed. -/
theorem ker_dual_evaluation (h : RingHom.ker π.toRingHom = Ideal.span {t})
    (x : AffineLifts π) {i : A →+* B} {d : B}
    (H : ∀ z, ∃ a b, z = i a + d * i b) (hs : d * d = 0)
    (φ : B →+* DualNumber K)
    (hi : ∀ a, φ (i a) = x.val a) (hd : φ d = DualNumber.eps) :
    RingHom.ker φ = Ideal.span {i t - d * i (algebraMap K A (x.val t).snd)} := by
  let w := algebraMap K A (x.val t).snd
  let g := i t - d * i w
  have hg : φ g = 0 := by
    unfold g w
    rw [map_sub, map_mul, hd, hi, hi, ← dual_parameter_value h, sub_self]
  apply le_antisymm
  · intro z hz
    obtain ⟨a, b, hb⟩ := H z
    have ha : a ∈ RingHom.ker π.toRingHom := by
      have e := congrArg TrivSqZeroExt.fst ((congrArg φ hb).symm.trans (RingHom.mem_ker.mp hz))
      rw [map_add, map_mul, hi, hd, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
        DualNumber.fst_eps, zero_mul, add_zero, x.property, TrivSqZeroExt.fst_zero] at e
      exact e
    rw [h, Ideal.mem_span_singleton] at ha
    obtain ⟨u, hu⟩ := ha
    let c := b + w * u
    have ec : z = g * i u + d * i c := by
      unfold g c
      refine hb.trans ?_
      rw [hu, map_add, map_mul, map_mul]
      exact factor_equation _ _ _ _ _
    have hc : c ∈ RingHom.ker π.toRingHom := by
      have e := congrArg TrivSqZeroExt.snd ((congrArg φ ec).symm.trans (RingHom.mem_ker.mp hz))
      rw [map_add, map_mul, hg, zero_mul, zero_add, map_mul, hd, hi, DualNumber.snd_mul,
        DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, zero_add, one_mul, x.property,
        TrivSqZeroExt.snd_zero] at e
      exact e
    rw [h, Ideal.mem_span_singleton] at hc
    obtain ⟨v, hv⟩ := hc
    refine Ideal.mem_span_singleton.mpr ⟨i u + d * i v, ?_⟩
    refine ec.trans ?_
    rw [hv, map_mul, mul_add, factor_infinitesimal d (i t) (i w) (i v) hs]
  · exact (Ideal.span_singleton_le_iff_mem _).mpr hg

end AlgebraicGeometry.RelPicard
