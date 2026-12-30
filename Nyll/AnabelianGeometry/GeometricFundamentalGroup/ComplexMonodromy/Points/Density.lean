/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Line
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Sections over infinite subsets are Zariski dense

Any choice of one point over each parameter in an infinite subset
suffices to detect equality in the integral algebra.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point

open Polynomial Set

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B]
  [Algebra K[X] B] [IsScalarTower K K[X] B] [IsDomain B] [Algebra.IsIntegral K[X] B]

/-- A section on an infinite set of parameters detects equality. -/
theorem eq_of_eval_eq {s : Set ℂ} (hs : s.Infinite)
    (a : ℂ → Point K B) (ha : ∀ z ∈ s, (a z).parameter = z)
    {b c : B} (h : ∀ z ∈ s, (a z).hom b = (a z).hom c) : b = c := by
  let I := ⨅ z : s, RingHom.ker (a z).hom.toRingHom
  have hI : I = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := K[X])
    apply bot_unique
    intro q hq
    rw [Ideal.mem_bot]
    by_contra hn
    obtain ⟨z, hz, hne⟩ := hs.exists_notMem_finite (q.rootSet_finite ℂ)
    apply hne
    rw [mem_rootSet_of_ne hn]
    have he := Ideal.mem_iInf.mp ((Ideal.mem_under K[X] I).mp hq) ⟨z, hz⟩
    rw [RingHom.mem_ker, ← RingHom.comp_apply, comp_algebraMap] at he
    simpa only [ha z hz, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using he
  have hbc : b - c ∈ I := by
    apply Ideal.mem_iInf.mpr
    intro z
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h z z.property
  rwa [hI, Ideal.mem_bot, sub_eq_zero] at hbc

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point
