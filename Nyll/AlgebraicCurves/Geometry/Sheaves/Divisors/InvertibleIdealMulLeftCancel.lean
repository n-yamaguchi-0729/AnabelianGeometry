/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility

/-! # Cancellation of invertible ideals -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

private theorem recover {R : Type*} [CommRing R] {a : R} (reg : IsRegular a)
    (J : Ideal R) (b : R) : a * b ∈ Ideal.span {a} * J ↔ b ∈ J := by
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨c, hc, eq⟩
    exact reg.left eq ▸ hc
  · exact fun hb => ⟨b, hb, rfl⟩

theorem IsInvertible.mul_left_cancel {X : Scheme.{u}}
    {I J J' : X.IdealSheafData} (hI : I.IsInvertible) (h : I * J = I * J') : J = J' := by
  choose U mem a reg span using hI.isEffectiveCartier
  refine ext_of_iSup_eq_top U (top_le_iff.mp fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, mem x⟩) ?_
  intro x
  have E := congrArg (fun K : X.IdealSheafData => K.ideal (U x)) h
  simp only [ideal_mul, Pi.mul_apply, span] at E
  ext b
  rw [← recover (reg x) _ b, E, recover (reg x)]

end AlgebraicGeometry.Scheme.IdealSheafData
