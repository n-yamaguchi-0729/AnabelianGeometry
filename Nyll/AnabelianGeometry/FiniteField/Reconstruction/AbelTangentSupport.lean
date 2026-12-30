/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualPoints
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint

/-! # Tangent lifts have the same underlying topological point -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}

private theorem dual_prime_iff (p : PrimeSpectrum (DualNumber K)) (a : DualNumber K) :
    a ∈ p.asIdeal ↔ a.fst = 0 := by
  constructor
  · intro ha
    by_contra hn
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem ha
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)))
  · intro ha
    apply p.isPrime.mem_of_pow_mem 2
    have hz : a ^ 2 = 0 := by
      apply TrivSqZeroExt.ext
      · rw [pow_two, TrivSqZeroExt.fst_mul, ha, zero_mul, TrivSqZeroExt.fst_zero]
      · rw [pow_two, DualNumber.snd_mul, ha, zero_mul, mul_zero, add_zero,
          TrivSqZeroExt.snd_zero]
    exact hz.symm ▸ p.asIdeal.zero_mem

/-- There is just one point on the dual-number test scheme. -/
theorem dual_spectrum_subsingleton (K : Type u) [Field K] :
    Subsingleton ↥(SquareZero.spec K K) := by
  change Subsingleton (PrimeSpectrum (DualNumber K))
  refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
  exact Ideal.ext fun a => (dual_prime_iff p a).trans (dual_prime_iff q a).symm

variable {pt : Spec (.of K) ⟶ C} (v : TangentPoints c pt K) {U : C.Opens}

/-- A tangent vector has the original point as its whole range. -/
theorem tangent_image (z : SquareZero.spec K K) (a : Spec (.of K)) : v.val z = pt a := by
  have : Subsingleton ↥(SquareZero.spec K K) := dual_spectrum_subsingleton K
  rw [Subsingleton.elim z (SquareZero.basePoint K K a)]
  exact congrArg (fun g : Spec (.of K) ⟶ C => g a) v.property.2

theorem tangent_inside (h : ⊤ ≤ pt ⁻¹ᵁ U) : ⊤ ≤ v.val ⁻¹ᵁ U := by
  intro z _
  change v.val z ∈ U
  rw [tangent_image v z (IsLocalRing.closedPoint K)]
  exact h (Set.mem_univ _)

theorem tangent_outside (h : pt ⁻¹ᵁ U = ⊥) : v.val ⁻¹ᵁ U = ⊥ := by
  apply bot_unique
  intro z hz
  change v.val z ∈ U at hz
  rw [tangent_image v z (IsLocalRing.closedPoint K)] at hz
  have m : (show ↥(Spec (.of K)) from IsLocalRing.closedPoint K) ∈ pt ⁻¹ᵁ U := hz
  rw [h] at m
  exact False.elim m

/-- The graph imposes the unit ideal on an affine open missing the point. -/
theorem tangent_graph_unit [IsSeparated c] (h : pt ⁻¹ᵁ U = ⊥)
    (hu : IsAffineOpen ((pullback.fst c (SquareZero.toBase K K)) ⁻¹ᵁ U)) :
    let f := pullback.fst c (SquareZero.toBase K K)
    let g := graphOver c v.val v.property.1
    g.ker.ideal ⟨f ⁻¹ᵁ U, hu⟩ = ⊤ := by
  intro f g
  have he : g ⁻¹ᵁ (f ⁻¹ᵁ U) = ⊥ := by
    rw [← Scheme.Hom.comp_preimage, show g ≫ f = v.val from graphOver_fst _ _ _]
    exact tangent_outside v h
  rw [Scheme.Hom.ker_apply]
  apply top_unique
  intro a _
  apply RingHom.mem_ker.mpr
  have : Subsingleton Γ(SquareZero.spec K K, g ⁻¹ᵁ (f ⁻¹ᵁ U)) := by rw [he]; infer_instance
  exact Subsingleton.elim _ _

end AlgebraicGeometry.RelPicard
