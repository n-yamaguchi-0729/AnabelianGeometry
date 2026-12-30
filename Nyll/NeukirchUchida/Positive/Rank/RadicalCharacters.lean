/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Eigenvector
public import Nyll.NeukirchUchida.Positive.SeparableGalois

/-! # Kummer characters on an algebraic closure with fixed coefficients -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic KummerTheory

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {ℓ : ℕ} [NeZero ℓ]

omit [NeZero ℓ] in
private theorem fixes_product_iff {ζ : Aˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    (g : Gal(A/K)) {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) {a b : ZMod ℓ}
    (ha : g x = (primitiveRootCoordinate hζ a : A) * x)
    (hb : g y = (primitiveRootCoordinate hζ b : A) * y) (m n : ℤ) :
    g (x ^ m * y ^ n) = x ^ m * y ^ n ↔ m • a + n • b = 0 := by
  let f := primitiveRootCoordinateAddHom hζ
  have hm : primitiveRootCoordinate hζ (m • a + n • b) =
      primitiveRootCoordinate hζ a ^ m * primitiveRootCoordinate hζ b ^ n := by
    change (f (m • a + n • b)).toMul = _
    rw [map_add, map_zsmul, map_zsmul]
    rfl
  have h₀ : primitiveRootCoordinate hζ 0 = 1 :=
    congrArg Additive.toMul (map_zero f)
  rw [map_mul, map_zpow₀, map_zpow₀, ha, hb, mul_zpow, mul_zpow, mul_mul_mul_comm,
    ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← hm,
    mul_eq_right₀ (mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy))]
  exact ⟨fun h ↦ primitiveRootCoordinate_injective hζ ((Units.ext h).trans h₀.symm),
    fun h ↦ by rw [h, h₀, Units.val_one]⟩

variable [IsAlgClosure K A]

/-- A nonzero radical whose power lies in the base determines a
continuous additive character of the absolute group. -/
theorem character_of_radical {ζ : Aˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    (hf : ∀ g : Gal(A/K), Fixes g ℓ) {x : A} (hx : x ≠ 0) {a : K}
    (ha : x ^ ℓ = algebraMap K A a) :
    ∃ c : Gal(A/K) → ZMod ℓ, Continuous c ∧ (∀ g h, c (g * h) = c g + c h) ∧
      ∀ g : Gal(A/K), g x = (primitiveRootCoordinate hζ (c g) : A) * x := by
  obtain ⟨d, hd, hm, he⟩ := root_character (⊤ : OpenSubgroup Gal(A/K)) hζ
    (fun g _ ↦ hf g) hx (fun g _ ↦ by rw [ha, g.commutes])
  let i (g : Gal(A/K)) : (⊤ : OpenSubgroup Gal(A/K)) := ⟨g, Subgroup.mem_top _⟩
  exact ⟨d ∘ i, hd.comp (continuous_id.subtype_mk _), fun g h ↦ hm (i g) (i h),
    fun g ↦ he (i g)⟩

omit [IsAlgClosure K A] in
/-- A primitive root in the base supplies both a coordinate in any
overfield and the fact that this coordinate system is fixed. -/
theorem fixed_coordinates {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    (∃ z : Aˣ, IsPrimitiveRoot z ℓ) ∧ ∀ g : Gal(A/K), Fixes g ℓ := by
  have h := hζ.map_of_injective (algebraMap K A).injective
  constructor
  · obtain ⟨z, hz⟩ := h.isUnit (NeZero.ne _)
    exact ⟨z, IsPrimitiveRoot.coe_units_iff.mp (hz.symm ▸ h)⟩
  intro g r hr
  obtain ⟨i, _, rfl⟩ := h.eq_pow_of_pow_eq_one hr
  rw [map_pow, g.commutes]

variable {L T : Type*} [Field L] [Field T] [Algebra L T] [IsGalois L T]

omit [NeZero ℓ] in
/-- An ordinary Kummer character with fixed coefficients is realized
by a nonzero radical in the given Galois extension. -/
theorem radical_of_character {ξ : Tˣ} (hξ : IsPrimitiveRoot ξ ℓ)
    (hf : ∀ g : Gal(T/L), Fixes g ℓ)
    (c : Gal(T/L) → ZMod ℓ) (hc : Continuous c) (hm : ∀ g h, c (g * h) = c g + c h) :
    ∃ (u : T) (b : L), u ≠ 0 ∧ u ^ ℓ = algebraMap L T b ∧
      ∀ g : Gal(T/L), g u = (primitiveRootCoordinate hξ (c g) : T) * u := by
  obtain ⟨u, hu, he⟩ := eigenvector hξ hf c hc hm
  have h : u ^ ℓ ∈ Set.range (algebraMap L T) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    rw [map_pow, he, mul_pow, ← Units.val_pow_eq_pow_val,
      primitiveRootCoordinate_pow_eq_one, Units.val_one, one_mul]
  obtain ⟨b, hb⟩ := h
  exact ⟨u, b, hu, hb.symm, he⟩

/-- Transport two radicals at once, keeping all relations between the
actions on their signed monomials. The two coefficients are identified
using arbitrary primitive roots in the two ground fields. -/
theorem transport_radicals (φ : Gal(A/K) ≃ₜ* Gal(T/L))
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) {ξ : L} (hξ : IsPrimitiveRoot ξ ℓ)
    {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) {a b : K}
    (ha : x ^ ℓ = algebraMap K A a) (hb : y ^ ℓ = algebraMap K A b) :
    ∃ (u v : T) (c d : L), u ≠ 0 ∧ v ≠ 0 ∧ u ^ ℓ = algebraMap L T c ∧
      v ^ ℓ = algebraMap L T d ∧ ∀ (g : Gal(A/K)) (m n : ℤ),
        g (x ^ m * y ^ n) = x ^ m * y ^ n ↔ φ g (u ^ m * v ^ n) = u ^ m * v ^ n := by
  obtain ⟨⟨z, hz⟩, hf⟩ := fixed_coordinates (A := A) hζ
  obtain ⟨⟨w, hw⟩, ht⟩ := fixed_coordinates (A := T) hξ
  obtain ⟨r, hr, hr', hrx⟩ := character_of_radical hz hf hx ha
  obtain ⟨s, hs, hs', hsy⟩ := character_of_radical hz hf hy hb
  obtain ⟨u, c, hu, hc, hru⟩ := radical_of_character hw ht (r ∘ φ.symm)
    (hr.comp φ.symm.continuous_toFun) (fun g h ↦ by rw [Function.comp_apply, map_mul, hr']; rfl)
  obtain ⟨v, d, hv, hd, hsv⟩ := radical_of_character hw ht (s ∘ φ.symm)
    (hs.comp φ.symm.continuous_toFun) (fun g h ↦ by rw [Function.comp_apply, map_mul, hs']; rfl)
  refine ⟨u, v, c, d, hu, hv, hc, hd, fun g m n ↦ ?_⟩
  rw [fixes_product_iff hz g hx hy (hrx g) (hsy g),
    fixes_product_iff hw (φ g) hu hv (hru _) (hsv _), Function.comp_apply,
    Function.comp_apply, φ.symm_apply_apply]

end Nyll.NeukirchUchida.Positive
