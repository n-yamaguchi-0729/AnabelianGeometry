/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.SemilocalUnits
public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalBoundaryDetection

/-!
# Inverting the original semilocal comparison

The original constant embeddings characterize the common constant map and
identify its inverse. Forward principal-unit preservation already implies
backward preservation at every rational source boundary place, because the
actual source residue value is nonzero and the common constant map is injective.
-/

@[expose] public section

namespace AlgebraicCurve

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]

/-- The actual inverse comparison restricts to the inverse of the already
constructed constant-unit equivalence. -/
theorem semilocalConstantEquiv_symm
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂) (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) :
    semilocalConstantEquiv hC₂ hC S₂ S e.symm v.symm
        (semilocalUnits_order_symm S S₂ e v hord) =
      (semilocalConstantEquiv hC hC₂ S S₂ e v hord).symm := by
  symm
  apply semilocalConstantEquiv_unique hC₂ hC S₂ S e.symm v.symm
    (semilocalUnits_order_symm S S₂ e v hord)
  intro a
  apply e.injective
  rw [e.apply_symm_apply]
  simpa only [MulEquiv.apply_symm_apply] using
    (semilocalConstantEquiv_apply hC hC₂ S S₂ e v hord
      ((semilocalConstantEquiv hC hC₂ S S₂ e v hord).symm a)).symm

/-- The standard zero extensions of the actual inverse constant comparisons
are inverse multiplicative equivalences on the original constant fields. -/
theorem semilocalConstantWithZeroEquiv_symm
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂) (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F)) :
    semilocalConstantWithZeroEquiv hC₂ hC S₂ S e.symm v.symm
        (semilocalUnits_order_symm S S₂ e v hord) =
      (semilocalConstantWithZeroEquiv hC hC₂ S S₂ e v hord).symm := by
  let θ := semilocalConstantEquiv hC hC₂ S S₂ e v hord
  let θ₀ := semilocalConstantWithZeroEquiv hC hC₂ S S₂ e v hord
  let η := semilocalConstantEquiv hC₂ hC S₂ S e.symm v.symm
    (semilocalUnits_order_symm S S₂ e v hord)
  let η₀ := semilocalConstantWithZeroEquiv hC₂ hC S₂ S e.symm v.symm
    (semilocalUnits_order_symm S S₂ e v hord)
  have hη : η = θ.symm := semilocalConstantEquiv_symm hC hC₂ S S₂ e v hord
  apply MulEquiv.ext
  intro b
  apply θ₀.injective
  rw [MulEquiv.apply_symm_apply]
  by_cases hb : b = 0
  · rw [hb, map_zero, map_zero]
  · let bU : K₂ˣ := Units.mk0 b hb
    calc
      θ₀ (η₀ b) = θ₀ (η bU : K) :=
        congrArg θ₀ (semilocalConstantWithZeroEquiv_apply_unit hC₂ hC S₂ S e.symm v.symm
          (semilocalUnits_order_symm S S₂ e v hord) bU)
      _ = (θ (η bU) : K₂) :=
        semilocalConstantWithZeroEquiv_apply_unit hC hC₂ S S₂ e v hord (η bU)
      _ = b := by rw [hη, MulEquiv.apply_symm_apply]; rfl

/-- At an original rational boundary place, forward principal-unit
preservation is already an equivalence; its inverse is proved by the actual
nonzero residue value and the injectivity of the shared constant map. -/
theorem hasValue_one_semilocalUnits_map_iff
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂))
    (e : semilocalUnits S ≃* semilocalUnits S₂) (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    (P : Place K F) (hP : P ∈ S) (hRat : P.IsRational)
    (hunit : ∀ u : semilocalUnits S,
      P.HasValue (u.val : F) 1 → (v P).HasValue ((e u).val : F₂) 1)
    (u : semilocalUnits S) :
    P.HasValue (u.val : F) 1 ↔ (v P).HasValue ((e u).val : F₂) 1 := by
  constructor
  · exact hunit u
  · intro htarget
    have hvalue : P.HasValue (u.val : F) (P.evalAt (u.val : F)) :=
      P.hasValue_evalAt_of_ord_nonneg hRat (u.val : F) u.val.ne_zero
        (by rw [u.property P hP])
    let a : Kˣ := Units.mk0 (P.evalAt (u.val : F))
      (semilocalUnits_hasValue_ne_zero S P hP u _ hvalue)
    let θ := semilocalConstantEquiv hC hC₂ S S₂ e v hord
    have hmap := hasValue_semilocalUnits_map_of_principalUnits hC hC₂ S S₂ e v hord
      P hunit u a hvalue
    have hθa : θ a = 1 := Units.ext (hmap.unique htarget)
    have ha : a = 1 := θ.injective (hθa.trans (map_one θ).symm)
    have havalue : P.evalAt (u.val : F) = 1 :=
      congrArg (fun z : Kˣ => (z : K)) ha
    simpa only [havalue] using hvalue

end AlgebraicCurve
