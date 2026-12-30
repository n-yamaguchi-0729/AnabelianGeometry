module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.NativeCoverPlaceCoefficientOrders
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationCoverCoefficientContraction

/-! # Restriction at the same arithmetic and geometric cyclic cover labels -/

public section

noncomputable section

open AlgebraicCurve
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Polynomial.algebra

/-- Transport the normalized order equation of the chosen arithmetic cusp
through the prescribed coordinates of the two original open fields. -/
theorem rationalPlace_nativeChart_orders_of_matching
    {k κ F E : Type} [Field k] [Field κ] [Algebra k κ] [Field F] [Field E]
    [Algebra k F] [Algebra κ E] [Algebra F E]
    (c : RatFunc k ≃ₐ[k] F) (C : RatFunc κ ≃ₐ[κ] E)
    (hc : C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
      (algebraMap F E).comp c.toRingHom)
    (v : Place k (RatFunc k)) (w : Place κ (RatFunc κ))
    (h : ∀ a, w.ord (algebraMap (RatFunc k) (RatFunc κ) a) = v.ord a) :
    ∀ a : F, (Place.congrRingEquiv C.toRingEquiv C.commutes w).ord (algebraMap F E a) =
      (Place.congrRingEquiv c.toRingEquiv c.commutes v).ord a := by
  intro a
  obtain ⟨z, rfl⟩ := c.surjective a
  let W := Place.congrRingEquiv C.toRingEquiv C.commutes w
  have hz : C (algebraMap (RatFunc k) (RatFunc κ) z) = algebraMap F E (c z) :=
    DFunLike.congr_fun hc z
  exact (congrArg W.ord hz.symm).trans
    ((Place.ord_congrRingEquiv C.toRingEquiv C.commutes w _).trans
      ((h z).trans (Place.ord_congrRingEquiv c.toRingEquiv c.commutes v z).symm))

end AnabelianGeometry.KummerTheory

namespace AlgebraicCurve.Place

/-- If the arithmetic orders are the actual restrictions of the two
geometric orders, then the selected arithmetic cover place lies above the
arithmetic base place. The finite place centers use this restriction. -/
theorem restrict_eq_of_coverField_orders
    {k κ F E L M : Type} [Field k] [Field κ] [Field F] [Field E] [Field L] [Field M]
    [Algebra k F] [Algebra k L] [Algebra κ E] [Algebra κ M]
    [Algebra F L] [Algebra E M] [Algebra F E] [Algebra L M]
    [IsScalarTower k F L] [IsScalarTower κ E M]
    [FiniteDimensional F L] [FiniteDimensional E M]
    (p : Place k F) (q : Place κ E) (v : Place k L) (w : Place κ M)
    (hSquare : (algebraMap E M).comp (algebraMap F E) =
      (algebraMap L M).comp (algebraMap F L))
    (hBase : ∀ x, q.ord (algebraMap F E x) = p.ord x)
    (hCover : ∀ x, w.ord (algebraMap L M x) = v.ord x)
    (hw : w.restrict E = q) :
    v.restrict F = p := by
  apply Place.ext
  ext x
  change algebraMap F L x ∈ v.toValuationSubring ↔ x ∈ p.toValuationSubring
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact iff_of_true v.toValuationSubring.zero_mem p.toValuationSubring.zero_mem
  have hxF := (map_ne_zero (algebraMap F L)).mpr hx
  have hxE := (map_ne_zero (algebraMap F E)).mpr hx
  have hxM := (map_ne_zero (algebraMap E M)).mpr hxE
  have hMap : algebraMap E M (algebraMap F E x) = algebraMap L M (algebraMap F L x) :=
    DFunLike.congr_fun hSquare x
  have h₁ : algebraMap F L x ∈ v.toValuationSubring ↔
      algebraMap E M (algebraMap F E x) ∈ w.toValuationSubring := by
    rw [v.mem_iff_ord_nonneg hxF, w.mem_iff_ord_nonneg hxM, hMap, hCover]
  have h₂ : algebraMap E M (algebraMap F E x) ∈ w.toValuationSubring ↔
      algebraMap F E x ∈ q.toValuationSubring := by
    change algebraMap F E x ∈ (w.restrict E).toValuationSubring ↔ _
    rw [hw]
  have h₃ : algebraMap F E x ∈ q.toValuationSubring ↔ x ∈ p.toValuationSubring := by
    rw [q.mem_iff_ord_nonneg hxE, p.mem_iff_ord_nonneg hx, hBase]
  exact h₁.trans (h₂.trans h₃)

end AlgebraicCurve.Place
