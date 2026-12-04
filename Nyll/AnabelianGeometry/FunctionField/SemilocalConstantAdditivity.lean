/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilocalPencilComparison
public import Nyll.AnabelianGeometry.FunctionField.SemilocalMinimalFunctions
public import Nyll.AnabelianGeometry.FunctionField.CofiniteConstantAdditivity
public import Nyll.AlgebraicCurves.FunctionFields.Constants.SemilocalUnits
public import Mathlib.Algebra.Ring.Equiv

/-!
# Constant additivity from three actual boundary places

The source minimal semilocal unit and its three distinct original values are
constructed by the existing minimal-function supplier and finite-boundary
normalization. Cofinitely many original shifts are actual semilocal units.
Their target affine expressions give the three coefficient equations, and the
cofinite functional-equation theorem proves additivity of the already defined
constant multiplicative equivalence. Its ring-equivalence structure is added
only after that proof.
-/

@[expose] public section

open AlgebraicCurve Module Filter

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]
  [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K] [IsAlgClosed K₂]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K₂ F₂]

/-- Three original boundary places force the internally constructed common
constant map to be additive. Every shifted unit, target affine expression,
and three-value equation used by the proof is constructed here. -/
theorem semilocalConstantWithZeroEquiv_map_add
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1) :
    ∀ z w : K,
      semilocalConstantWithZeroEquiv hC hC₂ (S : Set (Place K F))
          (S₂ : Set (Place K₂ F₂)) e v hord (z + w) =
        semilocalConstantWithZeroEquiv hC hC₂ (S : Set (Place K F))
            (S₂ : Set (Place K₂ F₂)) e v hord z +
          semilocalConstantWithZeroEquiv hC hC₂ (S : Set (Place K F))
            (S₂ : Set (Place K₂ F₂)) e v hord w := by
  obtain ⟨P₀, P₁, PInf, x, a, b, c, hP₀, hP₁, hPInf, hx,
    hxa, hxb, hxc, hab, hac, hbc⟩ := exists_minimal_semilocalUnit_three_values S hS
  have : Nonempty (Place K F) := ⟨P₀⟩
  have : Nonempty (Place K₂ F₂) := by
    obtain ⟨Q, -⟩ := hS₂
    exact ⟨Q⟩
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace_zero K F
  have : FiniteDimensional K₂ (LSpace (0 : Divisor K₂ F₂)) :=
    finiteDimensional_lSpace_zero K₂ F₂
  let θ : K ≃* K₂ := semilocalConstantWithZeroEquiv hC hC₂
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord
  have hθunit (d : Kˣ) : θ (d : K) =
      (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
        (S₂ : Set (Place K₂ F₂)) e v hord d : K₂) :=
    semilocalConstantWithZeroEquiv_apply_unit hC hC₂
      (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord d
  have hregular (P : Place K F) (hP : P ∈ S) : 0 ≤ P.ord (x.val : F) := by
    rw [x.property P hP]
  have hshift : ∀ᶠ t in cofinite,
      ∃ y : semilocalUnits (S : Set (Place K F)),
        (y.val : F) = (x.val : F) + algebraMap K F t :=
    eventually_exists_add_constant_semilocalUnit S ⟨P₀, hP₀⟩
      (fun P _ => P.isRational_iff_deg_eq_one.mpr
        (IsCurveOver.deg_eq_one_of_isAlgClosed P)) hregular
  have hthree : ∀ᶠ t in cofinite, ∃ A B : K₂,
      θ ((a : K) + t) = A * θ (a : K) + B ∧
      θ ((b : K) + t) = A * θ (b : K) + B ∧
      θ ((c : K) + t) = A * θ (c : K) + B := hshift.mono fun t ht => by
    obtain ⟨y, hy⟩ := ht
    obtain ⟨A, B, -, hvalues⟩ :=
      exists_affine_semilocalUnits_map_with_boundary_values hC hC₂ S S₂ hS₂
        e v hord hunit x y hx 1 t (by simpa only [map_one, one_mul] using hy)
    have hcoeff (P : Place K F) (hP : P ∈ S) (d : Kˣ)
        (hxd : P.HasValue (x.val : F) (d : K)) :
        θ ((d : K) + t) = A * θ (d : K) + B := by
      have hyd : P.HasValue (y.val : F) ((d : K) + t) := by
        rw [hy]
        exact hxd.add (P.hasValue_algebraMap t)
      let dt : Kˣ := Units.mk0 ((d : K) + t)
        (semilocalUnits_hasValue_ne_zero (S : Set (Place K F)) P hP y _ hyd)
      have hh := hvalues P hP d dt hxd hyd
      calc
        θ ((d : K) + t) =
            (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
              (S₂ : Set (Place K₂ F₂)) e v hord dt : K₂) := hθunit dt
        _ = A * (semilocalConstantEquiv hC hC₂ (S : Set (Place K F))
              (S₂ : Set (Place K₂ F₂)) e v hord d : K₂) + B := hh
        _ = A * θ (d : K) + B := by rw [hθunit d]
    exact ⟨A, B, hcoeff P₀ hP₀ a hxa, hcoeff P₁ hP₁ b hxb, hcoeff PInf hPInf c hxc⟩
  exact map_add_of_eventually_three_affine_values θ (a : K) (b : K) (c : K)
    hab hac hbc hthree

/-- The same original constant multiplicative equivalence, equipped with the
additivity proved from the actual three-boundary semilocal data. -/
noncomputable def semilocalConstantRingEquiv
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1) : K ≃+* K₂ :=
  MulEquiv.toRingEquiv (semilocalConstantWithZeroEquiv hC hC₂ (S : Set (Place K F))
    (S₂ : Set (Place K₂ F₂)) e v hord)
      (semilocalConstantWithZeroEquiv_map_add hC hC₂ S S₂ hS hS₂ e v hord hunit)

/-- The constructed ring equivalence has exactly the preceding multiplicative
map as its underlying function. -/
theorem semilocalConstantRingEquiv_apply
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂))
    (hS : 3 ≤ S.card) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (hunit : ∀ P ∈ S, ∀ u : semilocalUnits (S : Set (Place K F)),
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1) (a : K) :
    semilocalConstantRingEquiv hC hC₂ S S₂ hS hS₂ e v hord hunit a =
      semilocalConstantWithZeroEquiv hC hC₂ (S : Set (Place K F))
        (S₂ : Set (Place K₂ F₂)) e v hord a := rfl

end AnabelianGeometry.FunctionField
