/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusMultiplicativeJets

/-! # Local-unit jets by multiplicative interpolation

Represent each prescribed unit by a germ in the function field and interpolate
their ratios to one. Multiplying the congruence subgroup witnesses by the
original units recovers representatives with exactly the prescribed reductions.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Modulus

open LubinTate.Valuations

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Any finite system of local-unit jets, with the full multiplicities of a
modulus, is represented by one nonzero rational function. -/
theorem exists_unit_jets (D : Modulus K F)
    (u : ∀ v : Place K F, v.toValuationSubringˣ) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F, D v ≠ 0 →
      ∃ w : v.toValuationSubringˣ,
        ((w : v.toValuationSubring) : F) = f ∧
          unitReduction ((IsLocalRing.maximalIdeal v.toValuationSubring) ^ (D v)) w =
            unitReduction ((IsLocalRing.maximalIdeal v.toValuationSubring) ^ (D v)) (u v) := by
  let g (v : Place K F) : F := ((u v : v.toValuationSubring) : F)
  have nz (v : Place K F) : g v ≠ 0 := fun e => (u v).ne_zero (Subtype.ext e)
  obtain ⟨f, hf, ratio⟩ := Place.exists_multiplicative_jets D.support g
    (fun v _ => nz v) (fun v => D v)
  refine ⟨f, hf, fun v hv => ?_⟩
  obtain ⟨z, value, kernel⟩ := (v.congruentOne_iff_exists_congruenceUnit _ _).mp
    (ratio v (Finsupp.mem_support_iff.mpr hv))
  refine ⟨z * u v, ?_, ?_⟩
  · change ((z : v.toValuationSubring) : F) * g v = f
    rw [value, div_mul_cancel₀ _ (nz v)]
  · change unitReduction ((IsLocalRing.maximalIdeal v.toValuationSubring) ^ D v) z = 1 at kernel
    rw [map_mul, kernel, one_mul]

end AlgebraicCurve.Modulus
