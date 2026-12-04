/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerRelativeOverlap
public import Nyll.JacobianVarieties.Kummer.OpenGenericRootMembership
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenPlaceTransport

/-! # Generic Kummer equations of affine frames and their interior places -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Scheme.Modules

universe u v

namespace EtaleFundamentalGroups.Kummer.AffineKummerChartData

variable {X : Scheme.{u}} [IsIntegral X] {n : ℕ} (D : AffineKummerChartData X n)

/-- The chosen frame contains the generic point. -/
theorem genericPoint_mem_chartOpen (i : X) : genericPoint X ∈ D.chartOpen i :=
  ((genericPoint_spec X).mem_open_set_iff (D.chartOpen i).isOpen).mpr ⟨i, Set.mem_univ _, D.mem i⟩

/-- Send the unit radicand of a chosen chart to the actual function field. -/
def genericRadicand (i : X) : X.functionFieldˣ :=
  Units.map (X.presheaf.germ (D.chartOpen i) (genericPoint X)
    (D.genericPoint_mem_chartOpen i)).hom.toMonoidHom (D.radicand i)

/-- The transition between two frame equations is a power of the generic frame ratio. -/
theorem exists_genericRadicand_eq_pow_mul (i j : X) :
    ∃ c : X.functionFieldˣ, (D.genericRadicand j : X.functionField) =
      (c : X.functionField) ^ n * (D.genericRadicand i : X.functionField) := by
  let U := D.overlapOpen i j
  let hη : genericPoint X ∈ U := ⟨D.genericPoint_mem_chartOpen i, D.genericPoint_mem_chartOpen j⟩
  let g := X.presheaf.germ U (genericPoint X) hη
  refine ⟨Units.map g.hom.toMonoidHom (D.transitionUnit i j), ?_⟩
  have h := congrArg (fun a : Γ(X, U) ↦ g.hom a) (D.radicand_restrict i j)
  rw [map_mul, map_pow, ← D.transitionUnit_val] at h
  change g (X.presheaf.map (homOfLE (inf_le_right : U ≤ D.chartOpen j)).op (D.radicand j)) =
    g (D.transitionUnit i j) ^ n *
      g (X.presheaf.map (homOfLE (inf_le_left : U ≤ D.chartOpen i)).op (D.radicand i)) at h
  rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at h
  exact h

end EtaleFundamentalGroups.Kummer.AffineKummerChartData

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

omit [IsAlgClosed K] in
/-- The native generic chart equation belongs to the open Kummer group. At an interior
point it differs from the unit equation of that point's own chart by a power. -/
theorem mem_openKummerUnits_of_chart_genericRadicand
    (M : CurveModel K F) {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (n : ℕ+)
    (D : EtaleFundamentalGroups.Kummer.AffineKummerChartData X (n : ℕ)) (i : X) :
    Units.map (M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion).symm.toMonoidHom
        (D.genericRadicand i) ∈ Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n := by
  let : Algebra K X.functionField := (baseToFunctionField (j ≫ M.toBase)).toAlgebra
  let E := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  obtain ⟨Φ, hord, hstalk⟩ := M.exists_openPlaceEquiv_stalk_range_ord j
  intro v hv
  obtain ⟨x, hx⟩ := hstalk v hv
  let a := D.genericRadicand i
  let b := D.genericRadicand x.val
  have ho := hord v (E.symm (a : X.functionField))
  change (Φ v).ord (E (E.symm (a : X.functionField))) =
    v.ord (E.symm (a : X.functionField)) at ho
  rw [E.apply_symm_apply] at ho
  change (n : ℤ) ∣ v.ord (E.symm (a : X.functionField))
  rw [← ho]
  obtain ⟨c, hc⟩ := D.exists_genericRadicand_eq_pow_mul x.val i
  change (a : X.functionField) = (c : X.functionField) ^ (n : ℕ) * (b : X.functionField) at hc
  let e : X.presheaf.stalk x.val →+* (Φ v).toValuationSubring :=
    (algebraMap (X.presheaf.stalk x.val) X.functionField).codRestrict
      (Φ v).toValuationSubring.toSubring (by
        intro s
        rw [← hx]
        exact ⟨s, rfl⟩)
  let u :=
    Units.map (e.comp (X.presheaf.germ (D.chartOpen x.val) x.val (D.mem x.val)).hom).toMonoidHom
    (D.radicand x.val)
  have hu : ((u : (Φ v).toValuationSubring) : X.functionField) = (b : X.functionField) := by
    let : Nonempty (D.chartOpen x.val) := ⟨⟨x.val, D.mem x.val⟩⟩
    exact X.algebraMap_germ_eq_germToFunctionField (D.mem x.val) (D.radicand x.val)
  have hb : (Φ v).ord (b : X.functionField) = 0 := by
    rw [← hu]
    exact (Φ v).ord_coe_unit u
  rw [hc, (Φ v).ord_mul (pow_ne_zero _ c.ne_zero) b.ne_zero, hb, add_zero,
    ← zpow_natCast, (Φ v).ord_zpow]
  exact dvd_mul_right _ _

end AlgebraicCurve.CurveModel
