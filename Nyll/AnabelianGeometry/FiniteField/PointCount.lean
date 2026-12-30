/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.FiniteFieldCurveTrace

/-!
# Point-count consequences of an actual Frobenius-equivariant H¹ comparison

These deductions use the smooth proper curve trace formula at the first
Frobenius power. The comparison here is between the actual classical rational
ℓ-adic cohomology groups of the two geometric curves; the reconstruction
modules supply the comparisons arising from mixed arithmetic fundamental
groups. Properness is required here. Affine boundary contributions are
handled separately through inertia.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open EtaleCohomology.Classical EtaleCohomology.FiniteFieldCurve
open EtaleCohomology (finiteFieldFrobeniusRationalEllAdicCohomology)

namespace AnabelianGeometry.FiniteField

variable (k Ω : Type u) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω]
  [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  (ℓ p : ℕ) [Fact ℓ.Prime] [CharP k p]
  (X Y : Scheme.{u}) [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

local notation "cX" => (X ↘ Spec (CommRingCat.of k))
local notation "cY" => (Y ↘ Spec (CommRingCat.of k))
local notation "XΩ" => pullback cX (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
local notation "YΩ" => pullback cY (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
local notation "PX" => SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) cX
local notation "PY" => SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) cY

variable [IsProper (X ↘ Spec (CommRingCat.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (CommRingCat.of k))]
  [GeometricallyConnected (X ↘ Spec (CommRingCat.of k))]
  [IsProper (Y ↘ Spec (CommRingCat.of k))]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (CommRingCat.of k))]
  [GeometricallyConnected (Y ↘ Spec (CommRingCat.of k))]

/-- A Frobenius-equivariant comparison yields equality of the actual point counts. -/
theorem rationalPointCount_eq_of_equivariant (hℓp : ℓ ≠ p)
    (e : rationalEllAdicCohomology ℓ XΩ 1 ≃ₗ[ℚ_[ℓ]] rationalEllAdicCohomology ℓ YΩ 1)
    (he : ∀ x, e (finiteFieldFrobeniusRationalEllAdicCohomology k Ω X ℓ 1 x) =
      finiteFieldFrobeniusRationalEllAdicCohomology k Ω Y ℓ 1 (e x)) :
    Nat.card PX = Nat.card PY := by
  have hc : e.conj (finiteFieldFrobeniusRationalEllAdicCohomology k Ω X ℓ 1) =
      finiteFieldFrobeniusRationalEllAdicCohomology k Ω Y ℓ 1 := by
    apply LinearMap.ext
    intro y
    change e (finiteFieldFrobeniusRationalEllAdicCohomology k Ω X ℓ 1 (e.symm y)) = _
    rw [he, e.apply_symm_apply]
  apply Nat.cast_injective (R := ℚ_[ℓ])
  rw [smoothProperCurve_lefschetz k Ω ℓ p X hℓp,
    smoothProperCurve_lefschetz k Ω ℓ p Y hℓp, ← hc, LinearMap.trace_conj']

end AnabelianGeometry.FiniteField
