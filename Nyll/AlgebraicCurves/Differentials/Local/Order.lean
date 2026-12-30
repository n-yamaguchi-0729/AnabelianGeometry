/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Local parameters and scalar coordinates on differentials
-/

@[expose] public section

open KaehlerDifferential
noncomputable section

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (v : Place K F)

/-- Choose the parameter in the valuation ring once, for both residues and orders. -/
def uniformizerSubring : v.toValuationSubring :=
  (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose

theorem irreducible_uniformizerSubring : Irreducible v.uniformizerSubring :=
  (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose_spec

/-- A local parameter at the place. -/
def localParameter : {t : F // v.ord t = 1} :=
  ⟨v.uniformizerSubring, v.ord_coe_irreducible v.irreducible_uniformizerSubring⟩

/-- The uniformizer regarded as a field element. -/
def uniformizer : F := v.localParameter.val

@[simp]
theorem coe_uniformizerSubring : (v.uniformizerSubring : F) = v.uniformizer := rfl

theorem ord_uniformizer : v.ord v.uniformizer = 1 := v.localParameter.property

theorem uniformizer_ne_zero : v.uniformizer ≠ 0 := by
  exact fun e => zero_ne_one (v.ord_zero.symm.trans ((congrArg v.ord e).symm.trans
    v.ord_uniformizer))

/-- Differential of the local coordinate. -/
def dCoord : Ω[F⁄K] := D K F v.uniformizer

/-- Generation of the differential module by the coordinate differential. -/
class DCoordGenerates : Prop where
  /-- The coordinate differential spans the entire module. -/
  span_eq_top : Submodule.span F {v.dCoord} = ⊤

open Classical in
/-- Total scalar selection, also defined outside the line through the generator. -/
def lineScalar (R : Type*) [Field R] {M : Type*} [AddCommGroup M] [Module R M]
    (e m : M) : R :=
  if p : ∃ a : R, m = a • e then p.choose else 0

/-- The coefficient of a differential in the local coordinate. -/
def differentialCoeff (ω : Ω[F⁄K]) : F :=
  lineScalar F v.dCoord ω

theorem exists_eq_smul_dCoord [v.DCoordGenerates] (ω : Ω[F⁄K]) :
    ∃ f : F, ω = f • v.dCoord := by
  have all : Submodule.span F {v.dCoord} = ⊤ := DCoordGenerates.span_eq_top
  obtain ⟨a, e⟩ := Submodule.mem_span_singleton.mp
    (show ω ∈ Submodule.span F {v.dCoord} by rw [all]; exact Submodule.mem_top)
  exact ⟨a, e.symm⟩

theorem dCoord_ne_zero [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] : v.dCoord ≠ 0 := by
  intro hz
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  obtain ⟨a, e⟩ := v.exists_eq_smul_dCoord ω
  exact hω (e.trans (by rw [hz, smul_zero]))

theorem differentialCoeff_smul_dCoord_of_exists {ω : Ω[F⁄K]}
    (h : ∃ f : F, ω = f • v.dCoord) : v.differentialCoeff ω • v.dCoord = ω := by
  unfold differentialCoeff lineScalar
  split
  · exact h.choose_spec.symm
  · contradiction

theorem differentialCoeff_unique_of_ne_zero (hcoord : v.dCoord ≠ 0)
    {ω : Ω[F⁄K]} {f : F} (hf : ω = f • v.dCoord) : v.differentialCoeff ω = f :=
  smul_left_injective F hcoord
    ((v.differentialCoeff_smul_dCoord_of_exists ⟨f, hf⟩).trans hf)

theorem differentialCoeff_smul_dCoord [v.DCoordGenerates] (ω : Ω[F⁄K]) :
    v.differentialCoeff ω • v.dCoord = ω := by
  obtain ⟨c, hc⟩ := v.exists_eq_smul_dCoord ω
  exact v.differentialCoeff_smul_dCoord_of_exists ⟨c, hc⟩

theorem differentialCoeff_ne_zero [v.DCoordGenerates] {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    v.differentialCoeff ω ≠ 0 := by
  intro zero
  exact hω ((v.differentialCoeff_smul_dCoord ω).symm.trans (by rw [zero, zero_smul]))

/-- The local differential line in coordinates, with inverse given by scalar selection. -/
def parameterEquiv [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] : F ≃ₗ[F] Ω[F⁄K] where
  toFun a := a • v.dCoord
  invFun := v.differentialCoeff
  left_inv _ := v.differentialCoeff_unique_of_ne_zero v.dCoord_ne_zero rfl
  right_inv := v.differentialCoeff_smul_dCoord
  map_add' a b := add_smul a b v.dCoord
  map_smul' a b := mul_smul a b v.dCoord

theorem differentialCoeff_unique [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    {ω : Ω[F⁄K]} {f : F} (hf : ω = f • v.dCoord) : v.differentialCoeff ω = f :=
  (congrArg v.parameterEquiv.symm hf).trans (v.parameterEquiv.symm_apply_apply f)

@[simp]
theorem differentialCoeff_dCoord [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] :
    v.differentialCoeff v.dCoord = 1 := by
  have h : v.parameterEquiv 1 = v.dCoord := one_smul F v.dCoord
  exact (congrArg v.parameterEquiv.symm h.symm).trans (v.parameterEquiv.symm_apply_apply 1)

@[simp]
theorem differentialCoeff_zero [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] :
    v.differentialCoeff (0 : Ω[F⁄K]) = 0 :=
  map_zero v.parameterEquiv.symm

theorem differentialCoeff_add [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (ω η : Ω[F⁄K]) :
    v.differentialCoeff (ω + η) = v.differentialCoeff ω + v.differentialCoeff η :=
  map_add v.parameterEquiv.symm ω η

theorem differentialCoeff_smul [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (c : F) (ω : Ω[F⁄K]) :
    v.differentialCoeff (c • ω) = c * v.differentialCoeff ω :=
  map_smul v.parameterEquiv.symm c ω

/-- The order of the differential at the given place. -/
def ordDifferential (ω : Ω[F⁄K]) : ℤ :=
  v.ord (v.differentialCoeff ω)

theorem gate_ordDifferential_dCoord [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] :
    v.ordDifferential v.dCoord = 0 :=
  (congrArg v.ord v.differentialCoeff_dCoord).trans v.ord_one

theorem ordDifferential_smul [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    {c : F} (hc : c ≠ 0) {ω : Ω[F⁄K]} (hω : v.differentialCoeff ω ≠ 0) :
    v.ordDifferential (c • ω) = v.ord c + v.ordDifferential ω :=
  (congrArg v.ord (v.differentialCoeff_smul c ω)).trans (v.ord_mul hc hω)

end AlgebraicCurve.Place
end
