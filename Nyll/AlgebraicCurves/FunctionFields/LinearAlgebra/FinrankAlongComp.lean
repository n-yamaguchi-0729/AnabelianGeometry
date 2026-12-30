/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Mathlib.FieldTheory.Relrank

/-! # Computing degrees inside a common ambient field -/

public section

namespace AlgebraicCurve

variable {K F L M : Type*} [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra K L] [Algebra K M]

theorem finrankAlong_eq_fieldRange (φ : F →ₐ[K] L) :
    finrankAlong K φ = Module.finrank φ.fieldRange L := by
  let : Algebra F L := algebraAlong φ
  exact Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L)
    (RingHom.ext fun _ => rfl)

/-- Measuring the degree after embedding the target in another field
only requires the relative degree of the two images. -/
theorem finrankAlong_eq_relative_degree (φ : F →ₐ[K] L) (i : L →ₐ[K] M) :
    finrankAlong K φ = IntermediateField.relfinrank (i.comp φ).fieldRange i.fieldRange := by
  have preimage : (i.comp φ).fieldRange.comap i = φ.fieldRange := by
    ext x
    change (∃ y, i (φ y) = i x) ↔ ∃ y, φ y = x
    exact exists_congr fun y => i.injective.eq_iff
  rw [← IntermediateField.finrank_comap, preimage, finrankAlong_eq_fieldRange]

theorem finrankAlong_comp (φ : F →ₐ[K] L) (χ : L →ₐ[K] M) :
    finrankAlong K (χ.comp φ) = finrankAlong K φ * finrankAlong K χ := by
  have sub : (χ.comp φ).fieldRange ≤ χ.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ x, rfl⟩
  rw [finrankAlong_eq_relative_degree φ χ, finrankAlong_eq_fieldRange χ,
    IntermediateField.relfinrank_mul_finrank_top sub, finrankAlong_eq_fieldRange]

theorem finrankAlong_of_surjective (φ : F →ₐ[K] L) (hs : Function.Surjective φ) :
    finrankAlong K φ = 1 := by
  rw [finrankAlong_eq_fieldRange, ← IntermediateField.relfinrank_top_right,
    IntermediateField.relfinrank_eq_one_iff]
  exact fun x _ => hs x

theorem finrankAlong_id {K F : Type*} [Field K] [Field F] [Algebra K F] :
    finrankAlong K (AlgHom.id K F) = 1 :=
  finrankAlong_of_surjective _ Function.surjective_id

theorem finrankAlong_eq_relfinrank_fieldRange {K E : Type*} [Field K] [Field E] [Algebra K E]
    (A B : IntermediateField K E) (phi : A →ₐ[K] B) :
    finrankAlong K phi = IntermediateField.relfinrank (B.val.comp phi).fieldRange B := by
  have range_eq : B.val.fieldRange = B := by
    ext x
    exact ⟨by rintro ⟨a, rfl⟩; exact a.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  rw [finrankAlong_eq_relative_degree phi B.val, range_eq]

end AlgebraicCurve
