module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.NativeCoverPlaceCoefficientOrders
public import Nyll.AnabelianGeometry.KummerTheory.NativeCyclicKummerRecovery
public import Nyll.AnabelianGeometry.KummerTheory.SplitNativeCyclicLabelMatching
public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicBaseLabels

/-! # The original extending place of each matched cyclic cover cusp -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace AlgebraicCurve
open AlgebraicCurve.RationalFunctionField
open AnabelianGeometry.ProjectiveLine
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.decEq MvPolynomial.gradedAlgebra Polynomial.algebra

/-- For every actual projective cover boundary label, its literal native
place belongs to the selected original base fiber, and the exact same
native place comparison sends it to the target chart label. -/
theorem matchedNativeCyclicPlace_of_coverLabel
    {k κ F₁ F₂ L₁ L₂ : Type} [Field k] [Field κ] [Algebra k κ]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Algebra κ F₁] [Algebra κ F₂] [Algebra κ L₁] [Algebra κ L₂] [Algebra F₁ L₁] [Algebra F₂ L₂]
    [IsScalarTower κ F₁ L₁] [IsScalarTower κ F₂ L₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂]
    [IsGalois F₁ L₁] [IsGalois F₂ L₂]
    (s S T : Finset (Projectivization k (k × k))) (b : s) (E₁ E₂ : Finset k)
    (H : E₁ ≃ E₂) (P : CyclicRecoveryProjectiveLabels S T H)
    (n : ℕ+) (u : ℕ) (f : {d : s // d ≠ b} → k)
    (c : RatFunc κ ≃ₐ[κ] F₁) (C₁ : RatFunc κ ≃ₐ[κ] L₁) (C₂ : RatFunc κ ≃ₐ[κ] L₂)
    (hC : ∀ z, C₁.symm (algebraMap F₁ L₁ (c z)) = ratFuncPowerHom κ n n.pos z)
    (v₁ : s → Place κ F₁) (v₂ : s → Place κ F₂)
    (N : ∀ d, CyclicNativeFiberMatching (n : ℕ) u (C₁ RatFunc.X) (C₂ RatFunc.X) (v₁ d) (v₂ d))
    (hS : ∀ z : k, affinePoint z ∈ S ↔ z ∈ E₁)
    (hroot : ∀ z : E₁, ∃ i, z.val ^ (n : ℕ) = f i)
    (hBase : ∀ i : {d : s // d ≠ b}, v₁ i.val = Place.congrRingEquiv c.toRingEquiv c.commutes
      (placeOfPoint κ (algebraMap k κ (f i))))
    (hBaseInf : v₁ b = Place.congrRingEquiv c.toRingEquiv c.commutes (placeInfty κ))
    (hFinite : ∀ (i : {d : s // d ≠ b}) (z : E₁), z.val ^ (n : ℕ) = f i →
      ∀ w : Place.galoisPlaceFiber (L := L₁) (v₁ i.val),
        w.val = Place.congrRingEquiv C₁.toRingEquiv C₁.commutes
          (placeOfPoint κ (algebraMap k κ z.val)) →
        ((N i.val).placeMatching w).val = Place.congrRingEquiv C₂.toRingEquiv C₂.commutes
          (placeOfPoint κ (algebraMap k κ (H z).val)))
    (hInfinite : ∀ w : Place.galoisPlaceFiber (L := L₁) (v₁ b),
      ((N b).placeMatching w).val = Place.congrRingEquiv C₂.toRingEquiv C₂.commutes (placeInfty κ))
    (a : S) :
    ∃ (d : s) (w : Place.galoisPlaceFiber (L := L₁) (v₁ d)),
      w.val = Place.congrRingEquiv C₁.toRingEquiv C₁.commutes
        (rationalConfigurationBoundaryPlace k κ S a).val ∧
      ((N d).placeMatching w).val = Place.congrRingEquiv C₂.toRingEquiv C₂.commutes
        (rationalConfigurationBoundaryPlace k κ T (P.matching a)).val := by
  let sChart := Place.congrRingEquiv C₁.toRingEquiv C₁.commutes
  let tChart := Place.congrRingEquiv C₂.toRingEquiv C₂.commutes
  obtain ha | ⟨r, hr⟩ := eq_infinityPoint_or_exists_affinePoint a.val
  · let v : Place κ L₁ := sChart (placeInfty κ)
    have hR : v.restrict F₁ = v₁ b :=
      (cyclicCover_chart_place_restrict_label c C₁ n none hC).trans hBaseInf.symm
    let w : Place.galoisPlaceFiber (L := L₁) (v₁ b) := ⟨v, hR⟩
    have hEq : a = P.infinity := Subtype.ext (ha.trans P.sourceInfinity.symm)
    have ht : (P.matching a).val = infinityPoint := hEq.symm ▸ P.targetInfinity
    have h₁ := rationalConfiguration_boundaryPlace_of_infinityLabel k κ S a ha
    have h₂ := rationalConfiguration_boundaryPlace_of_infinityLabel k κ T (P.matching a) ht
    refine ⟨b, w, ?_, (hInfinite w).trans (congrArg tChart h₂).symm⟩
    change sChart (placeInfty κ) = sChart (rationalConfigurationBoundaryPlace k κ S a).val
    exact (congrArg sChart h₁).symm
  · let z : E₁ := ⟨r, (hS r).mp (hr ▸ a.property)⟩
    obtain ⟨i, hi⟩ := hroot z
    have hz : a = P.finiteLabel z := Subtype.ext (hr.trans (P.sourceAffine z).symm)
    have ht : (P.matching a).val = affinePoint (H z).val := hz.symm ▸ P.targetAffine z
    let rκ := algebraMap k κ r
    let v : Place κ L₁ := sChart (placeOfPoint κ rκ)
    have hp : rκ ^ (n : ℕ) = algebraMap k κ (f i) :=
      (map_pow (algebraMap k κ) r (n : ℕ)).symm.trans (congrArg (algebraMap k κ) hi)
    have hR : v.restrict F₁ = v₁ i.val := by
      have hR₀ := cyclicCover_chart_place_restrict_label c C₁ n (some rκ) hC
      change v.restrict F₁ = Place.congrRingEquiv c.toRingEquiv c.commutes
        (placeOfPoint κ (rκ ^ (n : ℕ))) at hR₀
      rw [hp, ← hBase i] at hR₀
      exact hR₀
    let w : Place.galoisPlaceFiber (L := L₁) (v₁ i.val) := ⟨v, hR⟩
    have h₁ := rationalConfiguration_boundaryPlace_of_affineLabel k κ S a r hr
    have h₂ := rationalConfiguration_boundaryPlace_of_affineLabel k κ T (P.matching a) (H z).val ht
    refine ⟨i.val, w, ?_, (hFinite i z hi w rfl).trans (congrArg tChart h₂).symm⟩
    change sChart (placeOfPoint κ rκ) = sChart (rationalConfigurationBoundaryPlace k κ S a).val
    exact (congrArg sChart h₁).symm

end AnabelianGeometry.KummerTheory
