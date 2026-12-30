/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-! # Invariance of the order image under an intertwining pair of field automorphisms -/

public section

namespace AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_smul
open AlgebraicCurve
namespace FibreSolG

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem mem_restrictAlong_iff (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (w : Place K F') (f :
  F) :
    f ∈ (w.restrictAlong φ hφ).toValuationSubring ↔ φ f ∈ w.toValuationSubring := Iff.rfl

theorem mem_smul_iff (σ : F' ≃ₐ[K] F') (w : Place K F') (x : F') :
    x ∈ (σ • w).toValuationSubring ↔ σ.symm x ∈ w.toValuationSubring := by
  rw [Place.integral_iff_order, Place.integral_iff_order]
  obtain ⟨y, rfl⟩ := σ.surjective x
  rw [Place.ord_smul, AlgEquiv.symm_apply_apply]

theorem deg_restrictAlong_mul_inertiaDegAlong (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (w :
  Place K F') :
    (w.restrictAlong φ hφ).deg * w.inertiaDegAlong φ hφ = w.deg := by
  have eq := Divisor.degree_pushforwardAlong φ hφ (Finsupp.single w (1 : ℤ))
  rw [Divisor.pushforwardAlong_single, Divisor.degree_single, Divisor.degree_single] at eq
  simp only [one_mul] at eq
  rw [Nat.mul_comm]
  exact_mod_cast eq

/-- Only the image of the order function matters. Zero cannot witness a positive value. -/
private theorem index_from_image (φ : F →ₐ[K] F') (w : Place K F') :
    w.ramificationIndexAlong φ =
      sInf {n : ℕ | 0 < n ∧ (n : ℤ) ∈ Set.range (fun x => w.ord (φ x))} := by
  change sInf {n : ℕ | 0 < n ∧ ∃ x : F, x ≠ 0 ∧ w.ord (φ x) = (n : ℤ)} = _
  apply congrArg (fun S : Set ℕ => sInf S)
  ext n
  refine and_congr_right fun pos => ⟨?_, ?_⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    intro zero
    change w.ord (φ x) = (n : ℤ) at hx
    rw [zero, map_zero, w.ord_zero] at hx
    omega

variable (α β : F →ₐ[K] F') (hα : α.toRingHom.IsIntegral) (hβ : β.toRingHom.IsIntegral)
  (σ : F' ≃ₐ[K] F') (τ : F ≃ₐ[K] F) (h : ∀ x, α (τ x) = σ (β x))
include h

theorem sq_symm (x : F) : σ.symm (α x) = β (τ.symm x) := by
  have e := congrArg σ.symm (h (τ.symm x))
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply] at e
  exact e

theorem _root_.AlgebraicCurve.Place.smul_restrictAlong (W : Place K F') :
    (σ • W).restrictAlong α hα = τ • (W.restrictAlong β hβ) := by
  ext x
  rw [mem_restrictAlong_iff, mem_smul_iff, mem_smul_iff, mem_restrictAlong_iff,
    sq_symm α β σ τ h]

private theorem order_image (W : Place K F') :
    Set.range (fun x => (σ • W).ord (α x)) = Set.range (fun x => W.ord (β x)) := by
  have eq (x : F) : (σ • W).ord (α (τ x)) = W.ord (β x) := by
    rw [h x, Place.ord_smul]
  ext n
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := τ.surjective x
    exact ⟨y, (eq y).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨τ x, eq x⟩

theorem _root_.AlgebraicCurve.Place.ramificationIndexAlong_smul (W : Place K F') :
    (σ • W).ramificationIndexAlong α = W.ramificationIndexAlong β := by
  rw [index_from_image, index_from_image, order_image α β σ τ h W]

theorem inertiaDegAlong_smul (W : Place K F') (hdeg : (W.restrictAlong β hβ).deg = 1) :
    (σ • W).inertiaDegAlong α hα = W.inertiaDegAlong β hβ := by
  have d : ((σ • W).restrictAlong α hα).deg = 1 := by
    rw [Place.smul_restrictAlong α β hα hβ σ τ h, Place.deg_smul, hdeg]
  calc
    _ = (σ • W).deg := by
      simpa only [d, one_mul] using deg_restrictAlong_mul_inertiaDegAlong α hα (σ • W)
    _ = W.deg := Place.deg_smul σ W
    _ = _ := by
      simpa only [hdeg, one_mul] using (deg_restrictAlong_mul_inertiaDegAlong β hβ W).symm

end FibreSolG

end AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_smul
