module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Ramification.GaloisPlaceFiber
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AnabelianGeometry.KummerTheory.RationalCyclicRamification

/-! # Literal coordinates of the actual cyclic extending-place fibers -/

public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.propDecidable

variable {k F L : Type} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [FiniteDimensional F L]

/-- In the actual coefficient charts, restriction of an extending place
is restriction along the literal power homomorphism. -/
theorem cyclicCover_place_restrict_chart
    (c : RatFunc k ≃ₐ[k] F) (C : RatFunc k ≃ₐ[k] L) (n : ℕ+) (w : Place k L)
    (hC : ∀ f, C.symm (algebraMap F L (c f)) = ratFuncPowerHom k n n.pos f) :
    (Place.congrEquiv c.toRingEquiv c.commutes).symm (w.restrict F) =
      ((Place.congrEquiv C.toRingEquiv C.commutes).symm w).restrictAlong (ratFuncPowerHom k n n.pos)
        (ratFuncPowerHom_isIntegral k n n.pos) := by
  apply Place.ext
  ext f
  change algebraMap F L (c f) ∈ w.toValuationSubring ↔
    C (ratFuncPowerHom k n n.pos f) ∈ w.toValuationSubring
  have heq : algebraMap F L (c f) = C (ratFuncPowerHom k n n.pos f) := by
    apply C.symm.injective
    rw [C.symm_apply_apply]
    exact hC f
  rw [heq]

/-- The finite-place fiber of the original cover is precisely the set of
roots of the base coordinate. Each root is the original place value of the
cover coordinate, with the same coefficient charts. -/
theorem exists_cyclicCoverPlaceFiber_roots [IsAlgClosed k] [IsGalois F L]
    (c : RatFunc k ≃ₐ[k] F) (C : RatFunc k ≃ₐ[k] L) (n : ℕ+) (b : k)
    (hC : ∀ f, C.symm (algebraMap F L (c f)) = ratFuncPowerHom k n n.pos f) :
    let v := Place.congrEquiv c.toRingEquiv c.commutes (placeOfPoint k b)
    ∃ e : {r : k // r ^ (n : ℕ) = b} ≃ Place.galoisPlaceFiber (L := L) v,
      (∀ r, (e r).val = Place.congrEquiv C.toRingEquiv C.commutes (placeOfPoint k r.val)) ∧
      ∀ r, (e r).val.HasValue (C RatFunc.X) r.val := by
  classical
  intro v
  let E₀ := Place.congrEquiv c.toRingEquiv c.commutes
  let E₁ := Place.congrEquiv C.toRingEquiv C.commutes
  let p := ratFuncPowerHom k n n.pos
  let hp := ratFuncPowerHom_isIntegral k n n.pos
  let f (r : {r : k // r ^ (n : ℕ) = b}) : Place.galoisPlaceFiber (L := L) v :=
    ⟨E₁ (placeOfPoint k r.val), by
      change (E₁ (placeOfPoint k r.val)).restrict F = E₀ (placeOfPoint k b)
      apply E₀.symm.injective
      have hc := cyclicCover_place_restrict_chart c C n (E₁ (placeOfPoint k r.val)) hC
      change E₀.symm ((E₁ (placeOfPoint k r.val)).restrict F) =
        (E₁.symm (E₁ (placeOfPoint k r.val))).restrictAlong p hp at hc
      rw [E₀.symm_apply_apply, hc, E₁.symm_apply_apply,
        ratFuncPower_restrict_placeOfPoint, r.property]⟩
  have hinj : Function.Injective f := by
    intro r₁ r₂ h
    apply Subtype.ext
    exact placeOfPoint_injective k (E₁.injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    intro w
    let W := E₁.symm w.val
    have hc : E₀.symm (w.val.restrict F) = W.restrictAlong p hp :=
      cyclicCover_place_restrict_chart c C n w.val hC
    have hv : W.restrictAlong p hp = placeOfPoint k b :=
      hc.symm.trans ((congrArg E₀.symm w.property).trans (E₀.symm_apply_apply _))
    rcases eq_placeOfPoint_or_eq_placeInfty k W with ⟨a, ha⟩ | hInf
    · have ha' : a ^ (n : ℕ) = b := by
        apply placeOfPoint_injective k
        rw [ha, ratFuncPower_restrict_placeOfPoint] at hv
        exact hv
      refine ⟨⟨a, ha'⟩, Subtype.ext ?_⟩
      change E₁ (placeOfPoint k a) = w.val
      exact (congrArg E₁ ha.symm).trans (E₁.apply_symm_apply w.val)
    · rw [hInf, ratFuncPower_restrict_placeInfty] at hv
      exact (placeOfPoint_ne_placeInfty k b hv.symm).elim
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, fun _ => rfl, ?_⟩
  intro r
  let a := placeOfPoint k r.val
  let hI : C.toAlgHom.toRingHom.IsIntegral := C.toRingEquiv.finite.to_isIntegral
  have hrestrict : (E₁ a).restrictAlong C.toAlgHom hI = a := by
    apply Place.ext
    ext z
    change C.symm (C z) ∈ a.toValuationSubring ↔ z ∈ a.toValuationSubring
    rw [C.symm_apply_apply]
  apply (Place.hasValue_restrictAlong_iff C.toAlgHom hI (E₁ a) RatFunc.X r.val).mp
  rw [hrestrict]
  exact ratFunc_placeOfPoint_hasValue_X r.val

/-- The actual infinite base place has exactly the original infinite place
of the cover as its fiber. -/
theorem cyclicCoverPlaceFiber_infty_iff [IsAlgClosed k]
    (c : RatFunc k ≃ₐ[k] F) (C : RatFunc k ≃ₐ[k] L) (n : ℕ+) (w : Place k L)
    (hC : ∀ f, C.symm (algebraMap F L (c f)) = ratFuncPowerHom k n n.pos f) :
    w.restrict F = Place.congrEquiv c.toRingEquiv c.commutes (placeInfty k) ↔
      w = Place.congrEquiv C.toRingEquiv C.commutes (placeInfty k) := by
  classical
  let E₀ := Place.congrEquiv c.toRingEquiv c.commutes
  let E₁ := Place.congrEquiv C.toRingEquiv C.commutes
  have hc := cyclicCover_place_restrict_chart c C n w hC
  constructor
  · intro hw
    have hr : (E₁.symm w).restrictAlong (ratFuncPowerHom k n n.pos)
        (ratFuncPowerHom_isIntegral k n n.pos) = placeInfty k :=
      hc.symm.trans ((congrArg E₀.symm hw).trans (E₀.symm_apply_apply _))
    apply E₁.symm.injective
    rw [E₁.symm_apply_apply]
    rcases eq_placeOfPoint_or_eq_placeInfty k (E₁.symm w) with ⟨a, ha⟩ | hInf
    · rw [ha, ratFuncPower_restrict_placeOfPoint] at hr
      exact (placeOfPoint_ne_placeInfty k _ hr).elim
    · exact hInf
  · intro hw
    apply E₀.symm.injective
    rw [E₀.symm_apply_apply, hc, hw, E₁.symm_apply_apply, ratFuncPower_restrict_placeInfty]

end AnabelianGeometry.KummerTheory
