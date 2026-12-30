/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Places.Differentials.IsRegularAtDAlgebraMap
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Nyll.AlgebraicCurves.Geometry.NonzeroDifferential

/-! # Regularity after changing the field of constants

Over a nontrivial restriction use the given local coordinate. At a trivial
restriction every coefficient is integral, so any nonzero differential
provides a coordinate. In both cases it suffices to differentiate an integral
element in the target valuation ring.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential

section

variable {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
    [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
    [IsScalarTower K K' F'] [IsScalarTower K F F'] [SMulCommClass K' F F']
    [PerfectField K'] [IsCurveOver K' F'] [Algebra.EssFiniteType K' F']

/-- A coefficient and a primitive integral in the target give a regular form there. -/
theorem Place.isRegularAt_map_smul_D (w : Place K' F') {c t : F}
    (hc : algebraMap F F' c ∈ w.toValuationSubring)
    (ht : algebraMap F F' t ∈ w.toValuationSubring) :
    w.IsRegularAt (KaehlerDifferential.map K K' F F' (c • D K F t)) := by
  have : IsScalarTower F F' Ω[F'⁄K'] := KaehlerDifferential.isScalarTower_of_tower K' F'
  obtain ⟨a, ha, eq⟩ := exists_mem_D_eq_smul_D_of_isCurveOver w w.ord_uniformizer ht
  refine ⟨algebraMap F F' c * a, mul_mem hc ha, ?_⟩
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, eq, w.dCoord_eq, mul_smul,
    algebraMap_smul]

/-- A regular differential stays regular over a place restricting to the given one. -/
theorem Place.IsRegularAt.map_of_comap {v : Place K F} {w : Place K' F'}
    {ω : Ω[F⁄K]} (regular : v.IsRegularAt ω)
    (eq : w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring) :
    w.IsRegularAt (KaehlerDifferential.map K K' F F' ω) := by
  obtain ⟨c, hc, rfl⟩ := regular
  have ht : v.uniformizer ∈ v.toValuationSubring :=
    v.integral_iff_order.mpr (by rw [v.ord_uniformizer]; exact zero_le_one)
  rw [← eq] at hc ht
  rw [v.dCoord_eq]
  exact w.isRegularAt_map_smul_D (K := K) hc ht

end

theorem isRegularAt_map_of_forall_isRegularAt_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
      [SMulCommClass K' F F']
    [IsAlgClosed K] [IsAlgClosed K'] [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver
      K' F']
    [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K' F']
    (_hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (_hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (_hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (S : Set (AlgebraicCurve.Place K F))
    (ω : Ω[F⁄K]) (hω : ∀ v : AlgebraicCurve.Place K F, v ∉ S → v.IsRegularAt ω) :
    ∀ w : AlgebraicCurve.Place K' F',
      w ∉ {w : AlgebraicCurve.Place K' F' | ∃ v ∈ S, w.toValuationSubring.comap (algebraMap F F') =
        v.toValuationSubring} →
        w.IsRegularAt (KaehlerDifferential.map K K' F F' ω) := by
  intro w outside
  let V := w.toValuationSubring.comap (algebraMap F F')
  by_cases trivialRestriction : V = ⊤
  · obtain ⟨t, ht⟩ := exists_D_ne_zero (K := K) (F := F)
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one IsCurveOver.finrank_kaehler ht ω
    have all (g : F) : g ∈ V := by rw [trivialRestriction]; exact Set.mem_univ _
    exact w.isRegularAt_map_smul_D (K := K) (all c) (all t)
  · have base (a : K) : algebraMap F F' (algebraMap K F a) ∈ w.toValuationSubring := by
      rw [← IsScalarTower.algebraMap_apply K F F', IsScalarTower.algebraMap_apply K K' F']
      exact w.algebraMap_mem' _
    obtain ⟨v, eq⟩ := Place.exists_toValuationSubring_eq_comap_of_ne_top
      (algebraMap F F') w base trivialRestriction
    exact (hω v (fun hv => outside ⟨v, hv, eq.symm⟩)).map_of_comap eq.symm

end AlgebraicCurve
