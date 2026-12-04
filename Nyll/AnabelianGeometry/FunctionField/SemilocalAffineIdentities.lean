/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilocalConstantAdditivity
public import Nyll.AnabelianGeometry.FunctionField.SemilocalPencilComparison
public import Mathlib.Tactic.Ring

/-!
# Exact affine identities for minimal semilocal units

After the common constant map has been proved additive, two distinct actual
boundary values determine both coefficients of each transported affine pencil.
The result is the original affine identity whenever its source is an actual
semilocal unit. No map on the rest of the function field is required.
-/

@[expose] public section

open AlgebraicCurve Module

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]
  [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K] [IsAlgClosed K₂]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K₂ F₂]

/-- For a minimal unit separating two boundary places, the original group
map preserves every affine expression that is itself a semilocal unit. The
constant ring equivalence is the one proved from the same three-boundary data. -/
theorem semilocalUnits_map_affine_of_two_boundary_values
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1)
    (x y : semilocalUnits (S : Set (Place K F)))
    (hx : IsMinimal (K := K) (x.val : F))
    (P Q : Place K F) (hP : P ∈ S) (hQ : Q ∈ S)
    (c d : Kˣ) (hcd : (c : K) ≠ (d : K))
    (hxc : P.HasValue (x.val : F) (c : K))
    (hxd : Q.HasValue (x.val : F) (d : K))
    (a b : K)
    (hxy : (y.val : F) = algebraMap K F a * (x.val : F) + algebraMap K F b) :
    ((e y).val : F₂) =
      algebraMap K₂ F₂ (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit a) *
          ((e x).val : F₂) +
        algebraMap K₂ F₂ (semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit b) := by
  have : Nonempty (Place K F) := ⟨P⟩
  have : Nonempty (Place K₂ F₂) := by
    obtain ⟨R, -⟩ := hS₂
    exact ⟨R⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  have : FiniteDimensional K₂ (LSpace (0 : Divisor K₂ F₂)) :=
    finiteDimensional_lSpace_zero K₂ F₂
  let σ : K ≃+* K₂ := semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit
  have hσunit (t : Kˣ) : σ (t : K) =
      (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
        (S₂ : Set (Place K₂ F₂)) e v hord t : K₂) :=
    semilocalConstantWithZeroEquiv_apply_unit hC hC₂
      (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord t
  obtain ⟨A, B, hexpr, hvalues⟩ :=
    exists_affine_semilocalUnits_map_with_boundary_values hC hC₂ S S₂ hS₂
      e v hord hunit x y hx a b hxy
  have hcoeff (R : Place K F) (hR : R ∈ S) (t : Kˣ)
      (hxt : R.HasValue (x.val : F) (t : K)) :
      σ a * σ (t : K) + σ b = A * σ (t : K) + B := by
    have hyt : R.HasValue (y.val : F) (a * (t : K) + b) := by
      rw [hxy]
      exact ((R.hasValue_algebraMap a).mul hxt).add (R.hasValue_algebraMap b)
    let atb : Kˣ := Units.mk0 (a * (t : K) + b)
      (semilocalUnits_hasValue_ne_zero (S : Set (Place K F)) R hR y _ hyt)
    have hh := hvalues R hR t atb hxt hyt
    have hσvalue : σ (a * (t : K) + b) = A * σ (t : K) + B := by
      calc
        σ (a * (t : K) + b) =
            (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
              (S₂ : Set (Place K₂ F₂)) e v hord atb : K₂) := hσunit atb
        _ = A * (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
              (S₂ : Set (Place K₂ F₂)) e v hord t : K₂) + B := hh
        _ = A * σ (t : K) + B := by rw [hσunit t]
    simpa only [map_add, map_mul] using hσvalue
  have hleft := hcoeff P hP c hxc
  have hright := hcoeff Q hQ d hxd
  have hσcd : σ (c : K) ≠ σ (d : K) := fun h => hcd (σ.injective h)
  have hA : A = σ a := by
    have hzero : (A - σ a) * (σ (c : K) - σ (d : K)) = 0 := by
      calc
        (A - σ a) * (σ (c : K) - σ (d : K)) =
            ((A * σ (c : K) + B) - (σ a * σ (c : K) + σ b)) -
              ((A * σ (d : K) + B) - (σ a * σ (d : K) + σ b)) := by ring
        _ = 0 := by rw [← hleft, ← hright, sub_self, sub_self, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hσcd))
  have hB : B = σ b := by
    rw [hA] at hleft
    exact (add_left_cancel hleft).symm
  calc
    ((e y).val : F₂) =
        algebraMap K₂ F₂ A * ((e x).val : F₂) + algebraMap K₂ F₂ B := hexpr
    _ = algebraMap K₂ F₂ (σ a) * ((e x).val : F₂) + algebraMap K₂ F₂ (σ b) :=
      congrArg₂ (fun q r : K₂ => algebraMap K₂ F₂ q * ((e x).val : F₂) + algebraMap K₂ F₂ r)
        hA hB

end AnabelianGeometry.FunctionField
