/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.PlacewiseAdditivity
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Field maps from cofinite values on generators

Corresponding values at cofinitely many original places determine a target
function uniquely. This correspondence is closed under field operations.
The ordinary intermediate-field induction therefore constructs a map on the
original function field from values on a field-generating family. Polynomial
relation preservation and a map on the whole field are not extra inputs.
-/

@[expose] public section

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]

/-- Corresponding original residue values outside a finite set of source places. -/
def CofiniteValueCorrespondence (σ : K →+* K₂)
    (v : Place K F → Place K₂ F₂) (f : F) (g : F₂) : Prop :=
  ∀ᶠ P in cofinite, ∃ a : K, P.HasValue f a ∧ (v P).HasValue g (σ a)

variable {σ : K →+* K₂} {v : Place K F → Place K₂ F₂}

/-- Constants have corresponding values at every original place. -/
theorem CofiniteValueCorrespondence.constant (σ : K →+* K₂)
    (v : Place K F → Place K₂ F₂) (a : K) :
    CofiniteValueCorrespondence σ v (algebraMap K F a) (algebraMap K₂ F₂ (σ a)) :=
  Filter.Eventually.of_forall fun P =>
    ⟨a, P.hasValue_algebraMap a, (v P).hasValue_algebraMap (σ a)⟩

/-- The two zero functions have corresponding values. -/
theorem CofiniteValueCorrespondence.zero (σ : K →+* K₂)
    (v : Place K F → Place K₂ F₂) : CofiniteValueCorrespondence σ v 0 0 := by
  simpa only [map_zero] using CofiniteValueCorrespondence.constant σ v 0

/-- The two unit functions have corresponding values. -/
theorem CofiniteValueCorrespondence.one (σ : K →+* K₂)
    (v : Place K F → Place K₂ F₂) : CofiniteValueCorrespondence σ v 1 1 := by
  simpa only [map_one] using CofiniteValueCorrespondence.constant σ v 1

/-- Corresponding cofinite values are preserved by addition. -/
theorem CofiniteValueCorrespondence.add {f₁ f₂ : F} {g₁ g₂ : F₂}
    (h₁ : CofiniteValueCorrespondence σ v f₁ g₁)
    (h₂ : CofiniteValueCorrespondence σ v f₂ g₂) :
    CofiniteValueCorrespondence σ v (f₁ + f₂) (g₁ + g₂) := by
  exact (Filter.Eventually.and h₁ h₂).mono fun P ⟨⟨a, hfa, hga⟩, ⟨b, hfb, hgb⟩⟩ => by
    refine ⟨a + b, hfa.add hfb, ?_⟩
    rw [map_add]
    exact hga.add hgb

/-- Corresponding cofinite values are preserved by multiplication. -/
theorem CofiniteValueCorrespondence.mul {f₁ f₂ : F} {g₁ g₂ : F₂}
    (h₁ : CofiniteValueCorrespondence σ v f₁ g₁)
    (h₂ : CofiniteValueCorrespondence σ v f₂ g₂) :
    CofiniteValueCorrespondence σ v (f₁ * f₂) (g₁ * g₂) := by
  exact (Filter.Eventually.and h₁ h₂).mono fun P ⟨⟨a, hfa, hga⟩, ⟨b, hfb, hgb⟩⟩ => by
    refine ⟨a * b, hfa.mul hfb, ?_⟩
    rw [map_mul]
    exact hga.mul hgb

/-- The target function is determined by corresponding cofinite values at
distinct original target places. -/
theorem CofiniteValueCorrespondence.unique_right
    [IsCurveOver K₂ F₂] [Infinite (Place K F)]
    (hv : Function.Injective v) {f : F} {g₁ g₂ : F₂}
    (h₁ : CofiniteValueCorrespondence σ v f g₁)
    (h₂ : CofiniteValueCorrespondence σ v f g₂) : g₁ = g₂ := by
  apply eq_of_eventually_same_value v hv
  exact (Filter.Eventually.and h₁ h₂).mono fun P ⟨⟨a, hfa, hga⟩, ⟨b, hfb, hgb⟩⟩ => by
    have hab : a = b := hfa.unique hfb
    exact ⟨σ a, hga, hab.symm ▸ hgb⟩

/-- Inversion is allowed outside the finite support of the original
principal divisor. The nonzero source and target residue values are proved
inside the argument, including the zero-function case by uniqueness. -/
theorem CofiniteValueCorrespondence.inv
    [IsCurveOver K F] [IsCurveOver K₂ F₂] [Infinite (Place K F)]
    (hv : Function.Injective v) {f : F} {g : F₂}
    (h : CofiniteValueCorrespondence σ v f g) :
    CofiniteValueCorrespondence σ v f⁻¹ g⁻¹ := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · have hg : g = 0 := h.unique_right hv (CofiniteValueCorrespondence.zero σ v)
    subst g
    simpa only [inv_zero] using CofiniteValueCorrespondence.zero σ v
  obtain ⟨D, hD, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  have hfinite : (↑D.support : Set (Place K F)).Finite := D.support.finite_toSet
  exact (Filter.Eventually.and h hfinite.eventually_cofinite_notMem).mono
    fun P ⟨⟨a, hfa, hga⟩, hP⟩ => by
      have hord : P.ord f = 0 := by
        rw [← hD]
        exact Finsupp.notMem_support_iff.mp hP
      have ha : a ≠ 0 := by
        intro ha
        have hpos : f = 0 ∨ 0 < P.ord f := by
          simpa only [ha, map_zero, sub_zero] using
            ((P.hasValue_iff_mem_and_eq_or_ord_sub_pos f a).mp hfa).2
        exact (ne_of_gt (hpos.resolve_left hf0)) hord
      refine ⟨a⁻¹, hfa.inv ha, ?_⟩
      rw [map_inv₀]
      exact hga.inv ((map_ne_zero σ).mpr ha)

/-- Cofinite values on a field-generating family extend to a unique ring
homomorphism on the original field. The extension is built using the existing
intermediate-field induction and the proved closure laws above. -/
theorem existsUnique_ringHom_of_adjoin_eq_top_of_cofinite_values
    [IsCurveOver K F] [IsCurveOver K₂ F₂] [Infinite (Place K F)]
    (σ : K →+* K₂) (v : Place K F → Place K₂ F₂) (hv : Function.Injective v)
    (S : Set F) (hS : IntermediateField.adjoin K S = ⊤)
    (hvalues : ∀ f ∈ S, ∃ g : F₂, CofiniteValueCorrespondence σ v f g) :
    ∃! φ : F →+* F₂, ∀ f, CofiniteValueCorrespondence σ v f (φ f) := by
  classical
  have hall (f : F) : ∃ g : F₂, CofiniteValueCorrespondence σ v f g := by
    have hf : f ∈ IntermediateField.adjoin K S := by
      rw [hS]
      trivial
    refine IntermediateField.adjoin_induction K
      (motive := fun x _ => ∃ y : F₂, CofiniteValueCorrespondence σ v x y)
      hvalues ?_ ?_ ?_ ?_ hf
    · intro a
      exact ⟨algebraMap K₂ F₂ (σ a), CofiniteValueCorrespondence.constant σ v a⟩
    · rintro x y _ _ ⟨x₂, hx⟩ ⟨y₂, hy⟩
      exact ⟨x₂ + y₂, hx.add hy⟩
    · rintro x _ ⟨x₂, hx⟩
      exact ⟨x₂⁻¹, hx.inv hv⟩
    · rintro x y _ _ ⟨x₂, hx⟩ ⟨y₂, hy⟩
      exact ⟨x₂ * y₂, hx.mul hy⟩
  choose f hf using hall
  let φ : F →+* F₂ :=
    { toFun := f
      map_zero' := (hf 0).unique_right hv (CofiniteValueCorrespondence.zero σ v)
      map_one' := (hf 1).unique_right hv (CofiniteValueCorrespondence.one σ v)
      map_add' := fun a b => (hf (a + b)).unique_right hv ((hf a).add (hf b))
      map_mul' := fun a b => (hf (a * b)).unique_right hv ((hf a).mul (hf b)) }
  refine ⟨φ, hf, ?_⟩
  intro ψ hψ
  apply RingHom.ext
  intro a
  exact (hψ a).unique_right hv (hf a)

/-- A bijection of original places transports the cofinite filter, so the
same value correspondence reverses using the inverse constant equivalence. -/
theorem CofiniteValueCorrespondence.symm
    (σ : K ≃+* K₂) (v : Place K F ≃ Place K₂ F₂) {f : F} {g : F₂}
    (h : CofiniteValueCorrespondence σ.toRingHom v f g) :
    CofiniteValueCorrespondence σ.symm.toRingHom v.symm g f := by
  have hpull := v.symm.injective.tendsto_cofinite.eventually h
  exact hpull.mono fun Q ⟨a, hfa, hga⟩ => by
    refine ⟨σ.toRingHom a, ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hga
    · simpa only [RingEquiv.symm_toRingHom_apply_toRingHom_apply] using hfa

end AnabelianGeometry.FunctionField
