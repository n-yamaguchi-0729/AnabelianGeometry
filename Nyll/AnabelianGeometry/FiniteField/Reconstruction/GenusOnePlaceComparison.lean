/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Restriction.EquivComapEqOrdEqDegEq
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenusOnePencilFiber
public import Nyll.AnabelianGeometry.FunctionField.CofiniteValueExtension

/-!
# Identifying every place by two pencils

Cofinite values give a field equivalence. To recover even the exceptional
places, including both pole fibers, use separation by a second pencil.
-/

public section

namespace AlgebraicCurve.DoublePencil

open Divisor AnabelianGeometry.FunctionField

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {x z : F} {q r s : Place K F}

/-- The two pencils separate points of the curve. -/
theorem SplitPoles.eq_of_same_fibers (hg : genusFF K F = 1)
    (hx : SplitPoles x q r) (hz : SplitPoles z q s) (hrs : r ≠ s)
    {v w : Place K F} (hf : Place.SamePencilFiber x v w)
    (hf' : Place.SamePencilFiber z v w) : v = w := by
  by_contra h
  apply hrs
  apply (existsUnique_partner hg v w q).unique
  · have hu := (Divisor.principal (K := K) (F := F)).neg_mem
      (mem_principal.mpr (hx.principal_of_same hg h hf))
    rwa [neg_sub, mem_principal] at hu
  · have hu := (Divisor.principal (K := K) (F := F)).neg_mem
      (mem_principal.mpr (hz.principal_of_same hg h hf'))
    rwa [neg_sub, mem_principal] at hu

variable {G : Type*} [Field G] [Algebra K G] {y : G} {e : Place K F ≃ Place K G}
  {σ : K ≃+* K}

omit [Algebra.EssFiniteType K F] in
theorem SplitPoles.cofinite (hx : SplitPoles x q r)
    (hv : ∀ v a, Place.HasValue v x a → (e v).HasValue y (σ a)) :
    CofiniteValueCorrespondence σ.toRingHom e x y := by
  apply ((Set.finite_singleton r).insert q).eventually_cofinite_notMem.mono
  intro v h
  have hr := hx.regular (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
  obtain ⟨a, ha, _⟩ := v.exists_hasValue_of_surjective
    (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _))
    (v.mem_toValuationSubring_of_ord_nonneg hr)
  exact ⟨a, ha, hv v a ha⟩

omit [Algebra.EssFiniteType K F] in
private theorem same_fiber_of_orders (φ : F ≃+* G)
    (hc : ∀ a : K, φ (algebraMap K F a) = algebraMap K G (σ a))
    (hx : φ x = y) (ho : ∀ v, (e v).ord y = v.ord x)
    (hv : ∀ v a, Place.HasValue v x a → (e v).HasValue y (σ a))
    (v : Place K F) (w : Place K G) (hw : ∀ f, w.ord (φ f) = v.ord f) :
    Place.SamePencilFiber y (e v) w := by
  by_cases hp : v.ord x < 0
  · exact Or.inr ⟨(ho v).trans_lt hp, hx ▸ (hw x).trans_lt hp⟩
  obtain ⟨a, ha, _⟩ := v.exists_hasValue_of_surjective
    (v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _))
    (v.mem_toValuationSubring_of_ord_nonneg (le_of_not_gt hp))
  refine Or.inl ⟨σ a, hv v a ha, ?_⟩
  rw [Place.hasValue_iff_vanishesAt_sub, Place.vanishesAt_iff] at ha ⊢
  rw [← hx, ← hc, ← map_sub, hw, map_eq_zero]
  exact ha

variable [IsCurveOver K G] [Algebra.EssFiniteType K G]

omit [Algebra.EssFiniteType K F] in
/-- Identify the transported valuation at every point using both coordinates. -/
theorem ord_eq_of_two_pencils {w : G} (hg : genusFF K G = 1)
    (hy : SplitPoles y (e q) (e r)) (hw : SplitPoles w (e q) (e s)) (hrs : r ≠ s)
    (ho : ∀ v, (e v).ord y = v.ord x) (ho' : ∀ v, (e v).ord w = v.ord z)
    (hv : ∀ v a, Place.HasValue v x a → (e v).HasValue y (σ a))
    (hv' : ∀ v a, Place.HasValue v z a → (e v).HasValue w (σ a))
    (φ : F ≃+* G) (hc : ∀ a : K, φ (algebraMap K F a) = algebraMap K G (σ a))
    (hx : φ x = y) (hz : φ z = w) :
    ∀ v f, (e v).ord (φ f) = v.ord f := by
  obtain ⟨d, _, hd, _⟩ :=
    Place.exists_equiv_comap_eq_and_ord_eq_and_deg_eq_of_ringEquiv σ φ hc
  intro v f
  have he : e v = d v := hy.eq_of_same_fibers hg hw (e.injective.ne hrs)
    (same_fiber_of_orders φ hc hx ho hv v (d v) (hd v))
    (same_fiber_of_orders φ hc hz ho' hv' v (d v) (hd v))
  rw [he, hd]

end AlgebraicCurve.DoublePencil
