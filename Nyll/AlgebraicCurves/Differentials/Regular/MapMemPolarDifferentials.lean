/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Places.Differentials.IsRegularAtDAlgebraMap
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental

import Nyll.AlgebraicCurves.FunctionFields.IsRegularAtMapIsRegularAt

/-! # Polar differentials under extension of constants

After clearing a possible simple pole downstairs, transport the regular form
and compare uniformizers by a quotient of order zero.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential

private theorem map_simple_pole {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
    [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
    [IsScalarTower K K' F'] [IsScalarTower K F F'] [SMulCommClass K' F F']
    [PerfectField K'] [IsCurveOver K' F'] [Algebra.EssFiniteType K' F']
    {v : Place K F} {w : Place K' F'} {ω : Ω[F⁄K]} (pole : v.HasSimplePoleAt ω)
    (eq : w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring)
    (order : w.ord (algebraMap F F' v.uniformizer) = 1) :
    w.HasSimplePoleAt (KaehlerDifferential.map K K' F F' ω) := by
  have cleared : v.IsRegularAt (v.uniformizer • ω) := by
    obtain ⟨a, ha, hω⟩ := pole
    exact ⟨_, ha, by rw [hω, mul_smul]⟩
  let t := algebraMap F F' v.uniformizer
  have nz : t ≠ 0 := (map_ne_zero _).mpr v.uniformizer_ne_zero
  have ratio : w.uniformizer * t⁻¹ ∈ w.toValuationSubring := by
    apply w.integral_iff_order.mpr
    rw [w.ord_mul w.uniformizer_ne_zero (inv_ne_zero nz), w.ord_inv, w.ord_uniformizer,
      show w.ord t = 1 from order, add_neg_cancel]
  obtain ⟨b, hb, h⟩ := cleared.map_of_comap eq
  refine ⟨t⁻¹ * b, ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_mem ratio hb
  · have : IsScalarTower F F' Ω[F'⁄K'] := KaehlerDifferential.isScalarTower_of_tower K' F'
    rw [mul_smul, ← h, LinearMap.map_smul, ← algebraMap_smul F' v.uniformizer]
    symm
    apply inv_smul_smul₀ nz

theorem map_mem_polarDifferentials_of_constantFieldExtension_of_isAlgClosed
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
      [SMulCommClass K' F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K' F']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (_hdK : ∀ v : Place K F, v.DCoordGenerates) (_hdK' : ∀ w : Place K' F', w.DCoordGenerates)
    (S : Set (Place K F)) :
    ∀ ω ∈ polarDifferentials K F S,
        KaehlerDifferential.map K K' F F' ω ∈ polarDifferentials K' F'
          {w : Place K' F' | ∃ v ∈ S, w.toValuationSubring.comap (algebraMap F F') =
            v.toValuationSubring} := by
  intro ω hω w
  refine ⟨isRegularAt_map_of_forall_isRegularAt_of_constantFieldExtension_of_isAlgClosed
    K F K' F' hfg hfg' hgen S ω (fun v => (hω v).1) w, ?_⟩
  rintro ⟨v, hv, eq⟩
  obtain ⟨u, -, order, unique⟩ :=
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
      K F K' F' hfg hfg' hgen v
  refine map_simple_pole ((hω v).2 hv) eq ?_
  rw [unique w eq, order, v.ord_uniformizer]

end AlgebraicCurve
