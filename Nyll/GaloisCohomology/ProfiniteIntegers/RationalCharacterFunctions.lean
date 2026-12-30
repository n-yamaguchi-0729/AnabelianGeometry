/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ContinuousAdditiveCharacters
public import Nyll.ProCGroups.Abelian.MixedPadicCharacters
public import Nyll.ValuedFieldTheory.LocalField.Padic.CompactDenominator
public import Mathlib.RingTheory.Localization.BaseChange

/-! # Continuous rational character functions as scalar extensions -/

@[expose] public section

universe u

open Function
open scoped TensorProduct

namespace ProCGroups.Abelian

variable (A : Type u) [Group A] [TopologicalSpace A] (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] padicCharacterModule

local notation "I" => Additive (A →ₜ* Multiplicative ℤ_[ℓ])
local notation "V" => additiveCharacterSpace A ℚ_[ℓ]

/-- Integral continuous character functions viewed over the adic field. -/
noncomputable def integralCharacterFunction : I →ₗ[ℤ_[ℓ]] V where
  toFun f := ⟨fun x ↦ ((f.toMul x).toAdd : ℚ_[ℓ]),
    (show Continuous (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) from continuous_subtypeVal).comp
      (continuous_toAdd.comp f.toMul.continuous), by
      intro x y
      dsimp only
      rw [map_mul, toAdd_mul, PadicInt.coe_add]⟩
  map_add' f g := Subtype.ext (funext fun x ↦ PadicInt.coe_add (f.toMul x).toAdd (g.toMul x).toAdd)
  map_smul' c f := Subtype.ext (funext fun x ↦ PadicInt.coe_mul c (f.toMul x).toAdd)

/-- An integral character is determined by its rational values. -/
theorem integralCharacterFunction_injective : Injective (integralCharacterFunction A ℓ) := by
  intro f g h
  apply ContinuousMonoidHom.ext
  intro x
  apply Multiplicative.toAdd.injective
  apply PadicInt.ext
  exact congrArg (fun v : V ↦ v.val x) h

variable [CompactSpace A]

private theorem has_integral_multiple (f : V) :
    ∃ n : ℕ, ∃ g : I, ((ℓ : ℤ_[ℓ]) ^ n) • f = integralCharacterFunction A ℓ g := by
  obtain ⟨n, hn⟩ := LocalFieldTheory.exists_pow_mul_norm_le_one ℓ
    f.val (additiveCharacterSpace.continuous f)
  let g : A →ₜ* Multiplicative ℤ_[ℓ] :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨(ℓ : ℚ_[ℓ]) ^ n * f.val x, hn x⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply PadicInt.ext
        change (ℓ : ℚ_[ℓ]) ^ n * f.val 1 = 0
        rw [additiveCharacterSpace.one, mul_zero]
      map_mul' := by
        intro x y
        apply Multiplicative.toAdd.injective
        apply PadicInt.ext
        change (ℓ : ℚ_[ℓ]) ^ n * f.val (x * y) =
          (ℓ : ℚ_[ℓ]) ^ n * f.val x + (ℓ : ℚ_[ℓ]) ^ n * f.val y
        rw [additiveCharacterSpace.mul, mul_add]
      continuous_toFun := continuous_ofAdd.comp
        ((continuous_const.mul (additiveCharacterSpace.continuous f)).subtype_mk hn) }
  refine ⟨n, Additive.ofMul g, ?_⟩
  apply Subtype.ext
  funext x
  change algebraMap ℤ_[ℓ] ℚ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ n) * f.val x =
    (ℓ : ℚ_[ℓ]) ^ n * f.val x
  rw [map_pow, map_natCast]

/-- The inclusion into continuous rational functions is localization.
Compactness provides the common integral denominator. -/
theorem integralCharacterFunction_localized :
    IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) (integralCharacterFunction A ℓ) where
  map_units s := by
    rw [← (Algebra.lsmul ℤ_[ℓ] (A := ℚ_[ℓ]) ℤ_[ℓ] V).commutes]
    exact (IsLocalization.map_units ℚ_[ℓ] s).map _
  surj f := by
    obtain ⟨n, g, he⟩ := has_integral_multiple A ℓ f
    have hℓ : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    exact ⟨(g, ⟨(ℓ : ℤ_[ℓ]) ^ n, mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hℓ)⟩), he⟩
  exists_of_eq h := by
    have h' := integralCharacterFunction_injective A ℓ h
    exact ⟨1, congrArg (fun g : I ↦ (1 : ℤ_[ℓ]) • g) h'⟩

attribute [local instance] integralCharacterFunction_localized

/-- Rationalizing all integral characters gives exactly the
continuous rational character functions on any compact group. -/
noncomputable def rationalCharacterFunction : ℚ_[ℓ] ⊗[ℤ_[ℓ]] I ≃ₗ[ℚ_[ℓ]] V :=
  (IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ]
    (integralCharacterFunction A ℓ)).equiv

/-- The rational comparison evaluates a pure tensor pointwise. -/
theorem rationalCharacterFunction_tmul (t : ℚ_[ℓ]) (f : I) :
    rationalCharacterFunction A ℓ (t ⊗ₜ[ℤ_[ℓ]] f) = t • integralCharacterFunction A ℓ f :=
  (IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ]
    (integralCharacterFunction A ℓ)).equiv_tmul t f

end ProCGroups.Abelian
