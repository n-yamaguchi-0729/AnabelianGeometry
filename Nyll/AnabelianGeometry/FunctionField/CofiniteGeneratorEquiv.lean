/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.CofiniteValueExtension

/-!
# Semilinear field equivalence from generating pairs

The two generators on each side may have poles. Matching values on
cofinite sets suffice to identify their field operations and relations.
-/

public section

open AlgebraicCurve

namespace AnabelianGeometry.FunctionField

variable {K F L G : Type*} [Field K] [Field F] [Algebra K F]
  [Field L] [Field G] [Algebra L G]
  [IsCurveOver K F] [IsCurveOver L G] [Infinite (Place K F)]

/-- A simultaneous comparison of two generating functions and their
values outside finite sets canonically extends the coefficient map. -/
theorem exists_ringEquiv_of_two_cofinite_generators
    (σ : K ≃+* L) (e : Place K F ≃ Place L G) {x z : F} {y w : G}
    (hx : CofiniteValueCorrespondence σ.toRingHom e x y)
    (hz : CofiniteValueCorrespondence σ.toRingHom e z w)
    (hS : IntermediateField.adjoin K ({x, z} : Set F) = ⊤)
    (hT : IntermediateField.adjoin L ({y, w} : Set G) = ⊤) :
    ∃ φ : F ≃+* G, (∀ a : K, φ (algebraMap K F a) = algebraMap L G (σ a)) ∧
      φ x = y ∧ φ z = w := by
  have : Infinite (Place L G) := Infinite.of_injective e e.injective
  obtain ⟨φ, hφ, _⟩ := existsUnique_ringHom_of_adjoin_eq_top_of_cofinite_values σ.toRingHom e
    e.injective _ hS (by
      rintro t (rfl | ht)
      · exact ⟨y, hx⟩
      · obtain rfl : t = z := ht
        exact ⟨w, hz⟩)
  obtain ⟨ψ, hψ, _⟩ := existsUnique_ringHom_of_adjoin_eq_top_of_cofinite_values
    σ.symm.toRingHom e.symm e.symm.injective _ hT (by
      rintro t (rfl | ht)
      · exact ⟨x, hx.symm σ e⟩
      · obtain rfl : t = w := ht
        exact ⟨z, hz.symm σ e⟩)
  have hs : Function.Surjective φ := by
    intro g
    have h := (hψ g).symm σ.symm e.symm
    exact ⟨ψ g, (hφ _).unique_right e.injective h⟩
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hs⟩, fun a => ?_,
    (hφ x).unique_right e.injective hx, (hφ z).unique_right e.injective hz⟩
  exact (hφ _).unique_right e.injective (CofiniteValueCorrespondence.constant σ.toRingHom e a)

end AnabelianGeometry.FunctionField
