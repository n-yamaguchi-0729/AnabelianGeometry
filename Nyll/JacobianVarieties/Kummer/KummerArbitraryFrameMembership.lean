/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Kummer.KummerChartGenericResidues
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.KummerBoundaryFrameChange

/-! # The generic equation of a pulled frame belongs to the open Kummer group -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry AlgebraicCurve CategoryTheory MonoidalCategory TopologicalSpace
open Scheme.Modules EtaleFundamentalGroups.Kummer

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A unit in the function field read off from any nonempty frame of the original
trivialization has order divisible by the exponent at every interior place. -/
theorem mem_openKummerUnits_of_frame_genericRadicand
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (n : ℕ+)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) (α : L.tensorPow (n : ℕ) ≅ 𝟙_ X.Modules)
    {V : X.Opens} [Nonempty V] {s : Γ(L, V)} (hs : IsFrameOn s V)
    (a : X.functionFieldˣ) (ha : (a : X.functionField) =
      X.germToFunctionField V (kummerFrameRadicand α s)) :
    Units.map (M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion).symm.toMonoidHom a ∈
      Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n := by
  obtain ⟨U, t, d, b, hmem, ht, hrad, _, hrel⟩ := exists_affineKummerFrameData hL (n : ℕ) α
  let D : AffineKummerChartData X (n : ℕ) := ⟨U, hmem, b, d, hrel⟩
  let i := genericPoint X
  let : Nonempty (D.chartOpen i) := ⟨⟨i, D.mem i⟩⟩
  obtain ⟨c, hc⟩ := exists_generic_unit_kummerFrameRadicand_eq α (ht i) hs
  have hbase := M.mem_openKummerUnits_of_chart_genericRadicand j n D i
  let E := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let d' := Units.map E.symm.toMonoidHom c
  have hp : d' ^ (n : ℕ) ∈ Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n := by
    intro v _
    change (n : ℤ) ∣ v.ord ((d' : F) ^ (n : ℕ))
    rw [← zpow_natCast, v.ord_zpow]
    exact dvd_mul_right _ _
  have hr : (D.genericRadicand i : X.functionField) =
    X.germToFunctionField (D.chartOpen i) (kummerFrameRadicand α (t i)) :=
    congrArg (X.germToFunctionField (D.chartOpen i)) (hrad i)
  have heq : Units.map E.symm.toMonoidHom a =
      d' ^ (n : ℕ) * Units.map E.symm.toMonoidHom (D.genericRadicand i) := by
    apply Units.ext
    change E.symm (a : X.functionField) =
      (E.symm (c : X.functionField)) ^ (n : ℕ) * E.symm (D.genericRadicand i : X.functionField)
    rw [ha, hc, map_mul, map_pow, hr]
  rw [heq]
  exact (Pic0.openKummerUnits K F (M.openBoundaryPlaces j) n).mul_mem hp hbase

end AlgebraicCurve.CurveModel
