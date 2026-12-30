/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Evaluation.PlaceValueRestrictAlong
public import Nyll.AnabelianGeometry.FunctionField.GraphPersistence
public import Nyll.AnabelianGeometry.FunctionField.PlacewiseAdditivity

/-! # Fixed fields of projections agreeing with a graph -/

public section

universe u

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

variable {K F G L : Type u} [Field K] [Field F] [Algebra K F]
  [Field G] [Algebra K G] [Field L] [Algebra K L]

/-- A deck transformation preserves the corresponding restriction. -/
theorem restrictAlong_deck (f : F →ₐ[K] L) (hf : f.toRingHom.IsIntegral)
    (σ : L ≃ₐ[K] L) (hσ : ∀ z, σ (f z) = f z) (W : Place K L) :
    (σ • W).restrictAlong f hf = W.restrictAlong f hf := by
  apply Place.ext
  refine SetLike.ext fun z => ?_
  change f z ∈ (σ • W).toValuationSubring ↔ f z ∈ W.toValuationSubring
  have h := Place.mem_aut_image σ W.toValuationSubring (f z)
  change σ (f z) ∈ (σ • W).toValuationSubring ↔ f z ∈ W.toValuationSubring at h
  rwa [hσ] at h

variable [IsAlgClosed K] [IsCurveOver K L]

/-- Every function has a residue value away from finitely many places. -/
theorem eventually_has_residue_value (x : L) :
    ∀ᶠ W : Place K L in cofinite, ∃ a : K, W.HasValue x a := by
  have hf := HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) x
  filter_upwards [hf.eventually_cofinite_notMem] with W hW
  have hz : W.ord x = 0 := not_ne_iff.mp hW
  obtain ⟨a, ha, -⟩ := W.exists_hasValue_of_surjective
    (W.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed W))
    (W.mem_toValuationSubring_of_ord_nonneg hz.ge)
  exact ⟨a, ha⟩

variable [Infinite (Place K L)]

/-- If the second projection agrees cofinitely with a function of the first,
each deck transformation of the first fixes the second subfield pointwise. -/
theorem deck_fixes_of_eventually_graph
    (e : Place K F → Place K G) (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (he : ∀ᶠ W : Place K L in cofinite, e (W.restrictAlong f hf) = W.restrictAlong g hg)
    (σ : L ≃ₐ[K] L) (hσ : ∀ z, σ (f z) = f z) (x : G) : σ (g x) = g x := by
  have hi : Function.Injective (fun W : Place K L => σ • W) := MulAction.injective σ
  apply eq_of_eventually_same_value _ hi
  filter_upwards [he, hi.tendsto_cofinite.eventually he,
    eventually_has_residue_value (K := K) (g x)]
    with W hW hσW hval
  obtain ⟨a, ha⟩ := hval
  refine ⟨a, (Place.hasValue_smul_iff σ W (g x) a).mpr ha, ?_⟩
  have hres : (σ • W).restrictAlong g hg = W.restrictAlong g hg :=
    hσW.symm.trans ((congrArg e (restrictAlong_deck f hf σ hσ W)).trans hW)
  rw [← Place.hasValue_restrictAlong_iff g hg, hres, Place.hasValue_restrictAlong_iff]
  exact ha

/-- Galois descent of the second field through the first projection. -/
theorem fieldRange_le_of_eventually_graph
    (e : Place K F → Place K G) (f : F →ₐ[K] L) (g : G →ₐ[K] L)
    (hf : f.toRingHom.IsIntegral) (hg : g.toRingHom.IsIntegral)
    (hfin : FiniteAlong K f) (hgal : @IsGalois F _ L _ (algebraAlong f))
    (he : ∀ᶠ W : Place K L in cofinite, e (W.restrictAlong f hf) = W.restrictAlong g hg) :
    g.fieldRange ≤ f.fieldRange := by
  let : Algebra F L := algebraAlong f
  have : IsScalarTower K F L := isScalarTower_along f
  have : FiniteDimensional F L := hfin
  have : IsGalois F L := hgal
  rintro _ ⟨x, rfl⟩
  change g x ∈ Set.range (algebraMap F L)
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (g x)).mpr
  intro σ
  exact deck_fixes_of_eventually_graph e f g hf hg he (σ.restrictScalars K) σ.commutes x

end AnabelianGeometry.FunctionField
