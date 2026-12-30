module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaRootMultiplier

/-! # Restriction of the common inertia parameter along a ramified extension -/

public section

noncomputable section

open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups.InverseSystems

namespace AnabelianGeometry.WeightFiltration

/-- Transport of the actual inertia action across a coefficient-preserving
embedding carries the cover parameter to its ramification-index power. At
index one this is the common-parameter comparison for a change of chart. -/
theorem placeInertiaConstantRootsEquiv_compare_parameter
    (K F L Ω Λ : Type)
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Field L] [Field Ω] [Field Λ]
    [Algebra K F] [Algebra K L] [Algebra K Ω] [Algebra K Λ]
    [Algebra F Ω] [Algebra L Λ] [IsScalarTower K F Ω] [IsScalarTower K L Λ]
    [IsSepClosure F Ω] [IsSepClosure L Λ]
    (p : Place K F) (w : Place K L)
    [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    [IsScalarTower K p.toValuationSubring Ω]
    [Algebra w.toValuationSubring Λ] [IsScalarTower w.toValuationSubring L Λ]
    [IsScalarTower K w.toValuationSubring Λ]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal]
    (R : Ideal (normalizationCommAlgCat w.toValuationSubring Λ)) [R.IsMaximal]
    (φ : F →ₐ[K] L) (a : Ω →ₐ[K] Λ)
    (ha : ∀ x : F, a (algebraMap F Ω x) = algebraMap L Λ (φ x))
    (e : ℕ) (hord : ∀ x : F, w.ord (φ x) = (e : ℤ) * p.ord x)
    (t b : (primeToRootsSystem K K).inverseLimit)
    (h : ∀ z : Ω,
      a (actualNormalizationInertiaElement p.toValuationSubring F Ω Q
          (placeInertiaConstantRootsEquiv K F Ω p Q t) z) =
        actualNormalizationInertiaElement w.toValuationSubring L Λ R
          (placeInertiaConstantRootsEquiv K L Λ w R b) (a z)) :
    t = b ^ e := by
  obtain ⟨f, hf⟩ := p.exists_ord_eq_one
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz, Place.ord_zero] at hf
    omega
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let : IsSepClosed Ω := IsSepClosure.sep_closed F
  apply (primeToRootsSystem K K).ext
  intro n
  have hn := InvertibleExponent.pos K n
  let : NeZero (n.val : Ω) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F Ω f) n.val
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne', eq_comm] at hz
    exact ((map_ne_zero (algebraMap F Ω)).mpr hf0) hz
  have htop : (a z) ^ n.val = algebraMap L Λ (φ f) :=
    (map_pow a z n.val).symm.trans ((congrArg a hz).trans (ha f))
  have h₁ := placeInertiaConstantRootsEquiv_apply_root K F Ω p Q t n f hf0 z hz
  have h₂ := placeInertiaConstantRootsEquiv_apply_root K L Λ w R b n
    (φ f) ((map_ne_zero φ).mpr hf0) (a z) htop
  have hco := (congrArg a h₁.symm).trans ((h z).trans h₂)
  rw [hf, zpow_one, map_mul, a.commutes, hord, hf, mul_one, zpow_natCast] at hco
  change projectionHom (primeToRootsSystem K K) n t =
    projectionHom (primeToRootsSystem K K) n (b ^ e)
  rw [map_pow]
  apply rootsOfUnity.coe_injective
  exact (algebraMap K Λ).injective (mul_right_cancel₀ ((map_ne_zero a).mpr hz0) hco)

end AnabelianGeometry.WeightFiltration
