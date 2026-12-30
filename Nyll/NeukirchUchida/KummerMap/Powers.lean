/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Relation

/-!
# Testing whether a Kummer class is trivial

Changing the source radical twists the target radical by the corresponding root
of unity. A radical fixed by the source subgroup therefore gives a fixed radical
on the target side.
-/

public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n : ℕ}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}
    {u x : B} {v y : A}

/-- Twisting both radicals by corresponding roots preserves the comparison. -/
theorem Pair.twist (hp : Pair φ H χ u v) (hχ : Equivariant φ H χ) (ξ : rootsOfUnity n B) :
    Pair φ H χ (ξ.val.val * u) ((χ ξ).val.val * v) := by
  intro g hg
  obtain ⟨ζ, h₁, h₂⟩ := hp g hg
  refine ⟨restrictRootsOfUnity (φ g) n ξ * ζ / ξ, ?_, ?_⟩
  · rw [Subgroup.coe_div, Units.val_div_eq_div_val]
    change φ g _ = (φ g ξ.val.val * ζ.val.val / ξ.val.val) * _
    rw [map_mul, h₁, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ξ.val.ne_zero]
  · rw [map_div, map_mul χ, hχ _ hg, Subgroup.coe_div, Units.val_div_eq_div_val]
    change g _ = (g (χ ξ).val.val * (χ ζ).val.val / (χ ξ).val.val) * _
    rw [map_mul, h₂, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (χ ξ).val.ne_zero]

variable [NeZero n]

/-- A prescribed source radical can be used in the definition of the correspondence. -/
theorem Rel.of_root (h : Rel φ H χ x y) (hχ : Equivariant φ H χ)
    (hx : x ≠ 0) (hu : u ^ n = x) : ∃ v : A, v ^ n = y ∧ Pair φ H χ u v := by
  obtain ⟨w, v, hw, hv, hp⟩ := h
  have hw₀ : w ≠ 0 := by
    rintro rfl
    exact hx (hw.symm.trans (zero_pow (NeZero.ne n)))
  let ξ : rootsOfUnity n B := rootsOfUnity.mkOfPowEq (u / w) (by rw [div_pow, hu, hw, div_self hx])
  refine ⟨(χ ξ).val.val * v, ?_, ?_⟩
  · rw [mul_pow, (mem_rootsOfUnity' _ _).mp (χ ξ).property, one_mul, hv]
  · have hξ : ξ.val.val * w = u := div_mul_cancel₀ _ hw₀
    exact hξ ▸ hp.twist hχ ξ

/-- Triviality of the source class implies triviality of the target class. -/
theorem Rel.pow_right (h : Rel φ H χ x y) (hχ : Equivariant φ H χ) (hx : x ≠ 0)
    (hx' : ∃ a : imageFixedField φ H, (a : B) ^ n = x) :
    ∃ b : fixedField H.toSubgroup, (b : A) ^ n = y := by
  obtain ⟨a, ha⟩ := hx'
  obtain ⟨b, hb, hp⟩ := h.of_root hχ hx ha
  refine ⟨⟨b, (mem_fixedField_iff _ _).mpr ?_⟩, hb⟩
  intro g hg
  obtain ⟨ζ, h₁, h₂⟩ := hp g hg
  have ha₀ : (a : B) ≠ 0 := fun e ↦ hx (by rw [← ha, e, zero_pow (NeZero.ne n)])
  have hζ : ζ = 1 := by
    apply rootsOfUnity.coe_injective
    apply mul_right_cancel₀ ha₀
    change ζ.val.val * a = 1 * a
    rw [← h₁, one_mul]
    exact (mem_fixedField_iff _ _).mp a.property (φ g) ⟨g, hg, rfl⟩
  simpa [hζ] using h₂

/-- Triviality of the two power classes is equivalent. -/
theorem Rel.pow_iff (h : Rel φ H χ x y) (hχ : Equivariant φ H χ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ a : imageFixedField φ H, (a : B) ^ n = x) ↔
      ∃ b : fixedField H.toSubgroup, (b : A) ^ n = y := by
  refine ⟨h.pow_right hχ hx, fun h' ↦ (rel_symm_iff.mp h).pow_right hχ.symm hy ?_⟩
  rwa [imageFixedField_target]

end Nyll.NeukirchUchida.KummerMap
