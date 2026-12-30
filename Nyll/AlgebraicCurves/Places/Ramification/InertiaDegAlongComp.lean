/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex
public import Mathlib.RingTheory.RamificationInertia.Inertia

/-! # Composition of inertia degrees via the tower of local valuation rings -/

@[expose] public section

namespace AlgebraicCurve.Place

section Restriction

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra.IsIntegral F L]

theorem inclusion_faithful (w : Place K L) :
    let : Algebra (w.restrict F).toValuationSubring w.toValuationSubring :=
      (restrictInclusion F w).toAlgebra
    FaithfulSMul (w.restrict F).toValuationSubring w.toValuationSubring := by
  intro alg
  apply (faithfulSMul_iff_algebraMap_injective
    (w.restrict F).toValuationSubring w.toValuationSubring).mpr
  intro x y eq
  apply Subtype.ext
  apply (algebraMap F L).injective
  exact congrArg (fun z : w.toValuationSubring => (z : L)) eq

/-- The place residue action agrees with multiplication by the image of a quotient class. -/
theorem inertia_at_maximalIdeal (w : Place K L) :
    let : Algebra (w.restrict F).toValuationSubring w.toValuationSubring :=
      (restrictInclusion F w).toAlgebra
    Ideal.inertiaDeg (IsLocalRing.maximalIdeal w.toValuationSubring)
      (w.restrict F).toValuationSubring = w.inertiaDeg F := by
  intro alg
  let A := (w.restrict F).toValuationSubring
  let B := w.toValuationSubring
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (restrictInclusion F w))
  have over := (IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm
  have : (IsLocalRing.maximalIdeal B).LiesOver (IsLocalRing.maximalIdeal A) := ⟨over⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal A)]
  let quotient : Algebra (↥A ⧸ IsLocalRing.maximalIdeal A) (↥B ⧸ IsLocalRing.maximalIdeal B) :=
    Ideal.Quotient.algebraQuotientOfLEComap over.le
  let placeAction : Algebra (w.restrict F).ResidueField w.ResidueField :=
    instAlgebraResidueFieldRestrictPushforward (F := F) w
  have same : quotient = placeAction := by
    apply Algebra.algebra_ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (restrictResidueMap_residue (F := F) w a).symm
  change @Module.finrank (w.restrict F).ResidueField w.ResidueField _ _ quotient.toModule =
    @Module.finrank (w.restrict F).ResidueField w.ResidueField _ _ placeAction.toModule
  rw [same]
  rfl

end Restriction

theorem inertiaDegAlong_comp {K F F' F'' : Type*} [Field K] [Field F]
  [Field F'] [Field F''] [Algebra K F] [Algebra K F'] [Algebra K F''] (φ : F →ₐ[K] F') (χ : F'
  →ₐ[K] F'') (hφ : φ.toRingHom.IsIntegral) (hχ : χ.toRingHom.IsIntegral) (hχφ : (χ.comp
  φ).toRingHom.IsIntegral) (W : Place K F'') : W.inertiaDegAlong (χ.comp φ) hχφ = W.inertiaDegAlong
  χ hχ * (W.restrictAlong χ hχ).inertiaDegAlong φ hφ := by
  let : Algebra F F' := algebraAlong φ
  let : Algebra F' F'' := algebraAlong χ
  let : Algebra F F'' := algebraAlong (χ.comp φ)
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : IsScalarTower K F' F'' := isScalarTower_along χ
  have : IsScalarTower K F F'' := isScalarTower_along (χ.comp φ)
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have : Algebra.IsIntegral F' F'' := isIntegral_along χ hχ
  have : Algebra.IsIntegral F F'' := isIntegral_along (χ.comp φ) hχφ
  let w := W.restrict F'
  let A := (w.restrict F).toValuationSubring
  let B := w.toValuationSubring
  let C := W.toValuationSubring
  let : Algebra A B := (restrictInclusion F w).toAlgebra
  let : Algebra B C := (restrictInclusion F' W).toAlgebra
  let : Algebra A C := (restrictInclusion F W).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A B := inclusion_faithful (F := F) w
  have : FaithfulSMul B C := inclusion_faithful (F := F') W
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (restrictInclusion F w))
  have : IsLocalHom (algebraMap B C) := inferInstanceAs (IsLocalHom (restrictInclusion F' W))
  have tower := (IsDiscreteValuationRing.ramificationIdx_and_inertiaDeg_tower A B C).2
  change W.inertiaDeg F = W.inertiaDeg F' * w.inertiaDeg F
  rw [mul_comm, ← inertia_at_maximalIdeal (F := F) W,
    ← inertia_at_maximalIdeal (F := F') W, ← inertia_at_maximalIdeal (F := F) w]
  exact tower

/-- The inertia degree of a place in a tower is the product of the two restriction degrees. -/
theorem inertiaDeg_eq_mul_inertiaDeg_restrict
    {K F E M : Type*} [Field K] [Field F] [Field E] [Field M]
    [Algebra K F] [Algebra K E] [Algebra K M] [Algebra F E] [Algebra E M] [Algebra F M]
    [IsScalarTower F E M] [IsScalarTower K F E] [IsScalarTower K E M] [IsScalarTower K F M]
    [Algebra.IsIntegral F E] [Algebra.IsIntegral E M] [Algebra.IsIntegral F M] (W : Place K M) :
    W.inertiaDeg F = W.inertiaDeg E * (W.restrict E).inertiaDeg F := by
  let f := IsScalarTower.toAlgHom K F E
  let g := IsScalarTower.toAlgHom K E M
  have eq : g.comp f = IsScalarTower.toAlgHom K F M :=
    AlgHom.ext fun x => (IsScalarTower.algebraMap_apply F E M x).symm
  have integral : (IsScalarTower.toAlgHom K F M).toRingHom.IsIntegral :=
    fun x => Algebra.IsIntegral.isIntegral (R := F) x
  have comp := inertiaDegAlong_comp f g
    (fun x => Algebra.IsIntegral.isIntegral (R := F) x)
    (fun x => Algebra.IsIntegral.isIntegral (R := E) x) (eq.symm ▸ integral) W
  have h : (g.comp f).toRingHom.IsIntegral := eq.symm ▸ integral
  have e : W.inertiaDegAlong (g.comp f) h = W.inertiaDeg F := by
    generalize hg : g.comp f = i at h ⊢
    have he := hg.symm.trans eq
    clear hg
    subst i
    rfl
  exact e.symm.trans comp

end AlgebraicCurve.Place
