/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierIdealEquiv
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.ChangeBaseSubscheme
public import Nyll.JacobianVarieties.Generalized.DivisorClassPoints
public import Nyll.SchemeTheory.Morphisms.UnramifiedClosedStalkLength

/-! # Étale boundary divisors have simple geometric multiplicities -/

public section

universe u v

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GeneralizedJacobian

namespace AlgebraicGeometry.GeneralizedJacobian

/-- The full scheme of marks remains étale after any field extension. -/
theorem modulusBaseMap_etale_changeBase {k K : Type u} [Field k] [Field K]
    {C : Scheme.{u}} {c : C ⟶ Spec (.of k)} {d : ℕ}
    (D : RelEffCartierDiv c d (𝟙 (Spec (.of k)))) (he : Etale (modulusBaseMap D))
    (s : Spec (.of K) ⟶ Spec (.of k)) :
    Etale (modulusBaseMap (D.changeBaseOfIdentity s)) :=
  MorphismProperty.of_isPullback (P := @Etale) (D.changeBaseOfIdentity_isPullback s) he

end AlgebraicGeometry.GeneralizedJacobian

namespace AlgebraicCurve.CurveModel

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))

/-- On the support the stalk ideal is maximal, hence the actual
function-field modulus has multiplicity one at every marked place. -/
theorem functionFieldModulus_eq_one_of_etale (he : Etale (modulusBaseMap D))
    (v : Place K F) (hv : M.functionFieldModulus D v ≠ 0) : M.functionFieldModulus D v = 1 := by
  let x := M.placeEquiv.symm v
  let I := modulusCurveIdeal D
  have hI : I.IsInvertible := modulusCurveIdeal_isInvertible D
  have hx : x.val ∈ I.support := by
    by_contra h
    exact hv ((M.cartierMultiplicity_eq_zero_iff I hI x).mpr h)
  have hr : x.val ∈ Set.range (modulusCurveMap D) := by
    change x.val ∈ ((modulusCurveMap D).ker.support : Set M.C) at hx
    rwa [Scheme.Hom.support_ker, (modulusCurveMap D).isClosedEmbedding.isClosed_range.closure_eq]
      at hx
  have hs : I.stalkIdeal x.val = IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) := by
    obtain ⟨z, hz⟩ := hr
    rw [← hz]
    exact (modulusCurveMap D).ker_stalkIdeal_eq_maximalIdeal_of_unramified_over_field
      (modulusBaseMap D) z
  change M.cartierMultiplicity I hI x = 1
  apply M.stalk_maximalIdeal_pow_injective x
  change IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) ^ M.cartierMultiplicity I hI x =
    IsLocalRing.maximalIdeal (M.C.presheaf.stalk x.val) ^ 1
  rw [← M.stalkIdeal_eq_maximalIdeal_pow I hI x, pow_one, hs]

end AlgebraicCurve.CurveModel
