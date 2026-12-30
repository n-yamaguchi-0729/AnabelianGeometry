/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Transport

/-!
# Operations on Kummer correspondences

Inverting both isomorphisms exchanges the two sides of the correspondence.
Multiplication and division can be checked on the radicals directly.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n : ℕ}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}
    {x x' : B} {y y' : A}

/-- The corresponding level on the other side. -/
def target (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K)) :
    OpenSubgroup Gal(B/L) :=
  ⟨H.toSubgroup.map φ.toMulEquiv.toMonoidHom, isOpen_map φ _ H.isOpen⟩

@[simp]
theorem imageFixedField_target :
    imageFixedField φ.symm (target φ H) = fixedField H.toSubgroup := by
  unfold imageFixedField target
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact (φ.symm_apply_apply t).symm ▸ ht
  · intro hg
    exact ⟨φ g, ⟨g, hg, rfl⟩, φ.symm_apply_apply g⟩

/-- A compatible coefficient isomorphism has compatible inverse. -/
theorem Equivariant.symm (hχ : Equivariant φ H χ) :
    Equivariant φ.symm (target φ H) χ.symm := by
  rintro _ ⟨g, hg, rfl⟩ ζ
  change χ.symm (restrictRootsOfUnity (φ.symm (φ g)) n ζ) = restrictRootsOfUnity (φ g) n (χ.symm ζ)
  rw [φ.symm_apply_apply, χ.symm_apply_eq, hχ g hg, χ.apply_symm_apply]

/-- The Kummer correspondence reverses when both isomorphisms are inverted. -/
theorem rel_symm_iff : Rel φ H χ x y ↔ Rel φ.symm (target φ H) χ.symm y x := by
  constructor
  · rintro ⟨u, v, hu, hv, hp⟩
    refine ⟨v, u, hv, hu, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨ζ, h₁, h₂⟩ := hp g hg
    refine ⟨χ ζ, ?_, ?_⟩
    · change φ.symm (φ g) v = _
      rwa [φ.symm_apply_apply]
    · rw [χ.symm_apply_apply]
      exact h₁
  · rintro ⟨v, u, hv, hu, hp⟩
    refine ⟨u, v, hu, hv, fun g hg ↦ ?_⟩
    obtain ⟨ζ, h₁, h₂⟩ := hp (φ g) ⟨g, hg, rfl⟩
    rw [φ.symm_apply_apply] at h₁
    exact ⟨χ.symm ζ, h₂, by rw [χ.apply_symm_apply]; exact h₁⟩

/-- Every nonzero target element has a corresponding nonzero source element. -/
theorem Equivariant.exists_rel_symm [IsGalois K A] [IsGalois L B] [IsAlgClosure K A]
    [NeZero n] (hχ : Equivariant φ H χ) (hy : y ∈ fixedField H.toSubgroup) (hy₀ : y ≠ 0) :
    ∃ x : B, x ∈ imageFixedField φ H ∧ x ≠ 0 ∧ Rel φ H χ x y := by
  obtain ⟨x, hx, hx₀, h⟩ := hχ.symm.exists_rel (by rwa [imageFixedField_target]) hy₀
  exact ⟨x, hx, hx₀, rel_symm_iff.mpr h⟩

/-- Multiply corresponding elements. -/
theorem Rel.mul (h : Rel φ H χ x y) (h' : Rel φ H χ x' y') :
    Rel φ H χ (x * x') (y * y') := by
  obtain ⟨u, v, rfl, rfl, h⟩ := h
  obtain ⟨u', v', rfl, rfl, h'⟩ := h'
  refine ⟨u * u', v * v', mul_pow .., mul_pow .., fun g hg ↦ ?_⟩
  obtain ⟨ζ, h₁, h₂⟩ := h g hg
  obtain ⟨ξ, h₃, h₄⟩ := h' g hg
  exact ⟨ζ * ξ, by rw [map_mul, h₁, h₃]; exact mul_mul_mul_comm ..,
    by rw [map_mul, h₂, h₄, map_mul]; exact mul_mul_mul_comm ..⟩

/-- Divide corresponding elements. -/
theorem Rel.div (h : Rel φ H χ x y) (h' : Rel φ H χ x' y') :
    Rel φ H χ (x / x') (y / y') := by
  obtain ⟨u, v, rfl, rfl, h⟩ := h
  obtain ⟨u', v', rfl, rfl, h'⟩ := h'
  refine ⟨u / u', v / v', div_pow .., div_pow .., fun g hg ↦ ?_⟩
  obtain ⟨ζ, h₁, h₂⟩ := h g hg
  obtain ⟨ξ, h₃, h₄⟩ := h' g hg
  refine ⟨ζ / ξ, ?_, ?_⟩
  · rw [map_div₀, h₁, h₃, ← div_mul_div_comm, Subgroup.coe_div, Units.val_div_eq_div_val]
  · rw [map_div₀, h₂, h₄, map_div, ← div_mul_div_comm, Subgroup.coe_div, Units.val_div_eq_div_val]

end Nyll.NeukirchUchida.KummerMap
