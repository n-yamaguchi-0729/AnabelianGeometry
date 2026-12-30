/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.AdditiveLevel

/-! # Normalized finite values in the ambient spectral norm -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory WithZero

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra L F]
    [FiniteDimensional K E] [FiniteDimensional L F]

variable {A : Type*} [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]

/-- The spectral norm of an algebraic element does not depend on
the field in which its minimal polynomial is computed. -/
theorem norm_embedding (i : E →ₐ[K] A) (x : E) :
    let _ := finiteExtensionSpectralNormedField K E
    let _ := ambientNorm K A
    ‖i x‖ = ‖x‖ := by
  let := localFieldNontriviallyNormedField K
  change spectralNorm K A (i x) = spectralNorm K E x
  rw [spectralNorm, spectralNorm, minpoly.algHom_eq i i.injective]

/-- The ambient norm and the discrete valuation induce the same ordering
on each finite extension. Their normalizations may be different. -/
theorem levelValue_le (i : E →ₐ[K] A) (x y : E) :
    let _ := ambientNorm K A
    levelValue K E x ≤ levelValue K E y ↔ ‖i x‖ ≤ ‖i y‖ := by
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  have := finiteExtensionSpectralIsUltrametricDist K E
  intro nA
  let w := NormedField.valuation (K := E)
  have : w.Compatible := Valuation.Compatible.ofValuation w
  change localIntegerValuation E x ≤ localIntegerValuation E y ↔ _
  rw [localIntegerValuation_apply, localIntegerValuation_apply, map_le_map_iff,
    ← Valuation.vle_iff_le, Valuation.vle_iff_le w, norm_embedding i, norm_embedding i]
  rfl

/-- Two elements have the same normalized value precisely when their
images have the same norm. -/
theorem levelValue_eq (i : E →ₐ[K] A) (x y : E) :
    let _ := ambientNorm K A
    levelValue K E x = levelValue K E y ↔ ‖i x‖ = ‖i y‖ := by
  intro normA
  rw [le_antisymm_iff, le_antisymm_iff (a := ‖i x‖)]
  exact and_congr (levelValue_le i x y) (levelValue_le i y x)

/-- Any additive isomorphism whose values are multiplicative determines
a surjective integer valuation, hence preserves the normalized valuation. -/
theorem levelValue_of_mul (f : E ≃+ F) (h₁ : f 1 = 1)
    (h : ∀ x y, levelValue L F (f (x * y)) = levelValue L F (f x * f y)) (x : E) :
    levelValue L F (f x) = levelValue K E x := by
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let := finiteExtensionSpectralNormedField L F
  let := finiteExtensionSpectralValuativeRel L F
  have := finiteExtensionSpectralIsNonarchimedeanLocalField L F
  let w : Valuation E ℤᵐ⁰ := {
    toFun z := levelValue L F (f z)
    map_one' := by rw [h₁, map_one]
    map_zero' := by rw [map_zero, map_zero]
    map_mul' x y := (h x y).trans (map_mul _ _ _)
    map_add_le_max' x y := by rw [map_add]; exact (levelValue L F).map_add _ _ }
  have he := integer_valuation_unique w ((localIntegerValuation_surjective F).comp f.surjective)
  exact DFunLike.congr_fun he x

/-- When passing to a pair of subextensions, it is enough to test
multiplicativity of values on any larger level. -/
theorem levelValue_of_inclusion {M : Type*} [Field M] [Algebra L M] [FiniteDimensional L M]
    (i : F →ₐ[L] M) (f : E ≃+ F) (h₁ : f 1 = 1)
    (h : ∀ x y, levelValue L M (i (f (x * y))) = levelValue L M (i (f x) * i (f y)))
    (x : E) : levelValue L F (f x) = levelValue K E x := by
  apply levelValue_of_mul f h₁ _ x
  intro a b
  apply (levelValue_eq i _ _).mpr
  rw [map_mul i]
  exact (levelValue_eq (AlgHom.id L M) _ _).mp (h a b)

end Nyll.NeukirchUchida.Local
