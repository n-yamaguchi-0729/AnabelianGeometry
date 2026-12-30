/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Sections.SectionRatioCongruence
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme
public import Nyll.SchemeTheory.Divisors.StalkIdealExt

/-! # Full place congruence forces equality on the original modulus -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  (M : CurveModel K F) (I : M.C.IdealSheafData) (hI : I.IsInvertible)

/-- A ratio of two actual stalk units is congruent to one precisely when
their difference lies in the full Cartier stalk ideal. -/
theorem congruentOne_stalkUnit_ratio_iff (x : closedPoints M.C)
    (a b : (M.C.presheaf.stalk x.val)ˣ) :
    (M.placeOfPoint x).CongruentOne (M.cartierMultiplicity I hI x)
        (M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField a) /
          M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField b)) ↔
      (a : M.C.presheaf.stalk x.val) - (b : M.C.presheaf.stalk x.val) ∈ I.stalkIdeal x.val := by
  let r : M.C.presheaf.stalk x.val →+* F := M.ffEquiv.symm.toRingHom.comp
    (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField)
  have hinv : r ((b⁻¹ : (M.C.presheaf.stalk x.val)ˣ) : M.C.presheaf.stalk x.val) = (r b)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, Units.inv_mul, map_one]
  have hfield : M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField
        ((a * b⁻¹ : (M.C.presheaf.stalk x.val)ˣ) : M.C.presheaf.stalk x.val)) =
      M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField a) /
        M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField b) := by
    change r ((a * b⁻¹ : (M.C.presheaf.stalk x.val)ˣ) : M.C.presheaf.stalk x.val) = r a / r b
    rw [Units.val_mul, map_mul, hinv, div_eq_mul_inv]
  rw [← hfield, M.congruentOne_stalkUnit_iff,
    ← M.stalkIdeal_eq_maximalIdeal_pow I hI x]
  constructor
  · intro h
    have hm := (I.stalkIdeal x.val).mul_mem_right (b : M.C.presheaf.stalk x.val) h
    rw [Units.val_mul, sub_mul, mul_assoc, Units.inv_mul, mul_one, one_mul] at hm
    exact hm
  · intro h
    have hm := (I.stalkIdeal x.val).mul_mem_right
      ((b⁻¹ : (M.C.presheaf.stalk x.val)ˣ) : M.C.presheaf.stalk x.val) h
    rw [sub_mul, Units.mul_inv] at hm
    exact hm

/-- A global rational ratio satisfying the original full place modulus
identifies the restrictions of its two sections on the entire closed scheme. -/
theorem pullbackSection_eq_of_congruentOne_ratio
    {L : M.C.Modules} (hL : Scheme.Modules.IsInvertible L)
    (s t : 𝟙_ M.C.Modules ⟶ L) (f : F)
    (hf : (M.cartierModulus I hI).CongruentOne f)
    (hratio : ∀ (U : M.C.affineOpens) [Nonempty U.val]
      (τ : L.restrict U.val.ι ≅ 𝟙_ (U.val : Scheme.{u}).Modules),
      f = M.ffEquiv.symm (M.C.germToFunctionField U.val (coeff s U.val τ.hom)) /
        M.ffEquiv.symm (M.C.germToFunctionField U.val (coeff t U.val τ.hom)))
    (hsI : ∀ z : I.subscheme, I.subschemeι z ∉ (zeroSchemeIdeal s).support)
    (htI : ∀ z : I.subscheme, I.subschemeι z ∉ (zeroSchemeIdeal t).support) :
    pullbackUnitHom I.subschemeι s = pullbackUnitHom I.subschemeι t := by
  apply (hL.pullbackSection_eq_iff_zeroSchemeIdeal_sub_le I s t).mpr
  apply Scheme.IdealSheafData.le_iff_stalkIdeal_le.mpr
  intro y
  by_cases hy : y ∈ I.support
  · have hyrange : y ∈ Set.range I.subschemeι := by
      rw [I.range_subschemeι]
      exact hy
    obtain ⟨z, rfl⟩ := hyrange
    let x : closedPoints M.C := ⟨I.subschemeι z, M.isClosed_cartierPoint I hI z⟩
    obtain ⟨U, hxU, _hUtop, ⟨τ⟩⟩ := hL.exists_restrict_iso (V := ⊤) (x := x.val) trivial
    have : Nonempty U.val := ⟨⟨x.val, hxU⟩⟩
    obtain ⟨a, ha⟩ := hL.isUnit_coeff_germ_of_notMem_support s U τ x.val hxU (hsI z)
    obtain ⟨b, hb⟩ := hL.isUnit_coeff_germ_of_notMem_support t U τ x.val hxU (htI z)
    have hxmod : M.cartierModulus I hI (M.placeOfPoint x) ≠ 0 := by
      rw [M.cartierModulus_placeOfPoint I hI x]
      intro hz
      exact (M.cartierMultiplicity_eq_zero_iff I hI x).mp hz hy
    have hc := hf.2 (M.placeOfPoint x) hxmod
    rw [M.cartierModulus_placeOfPoint I hI x, hratio U τ] at hc
    have hmem : (a : M.C.presheaf.stalk x.val) - (b : M.C.presheaf.stalk x.val) ∈
        I.stalkIdeal x.val := by
      apply (M.congruentOne_stalkUnit_ratio_iff I hI x a b).mp
      simpa only [ha, hb, M.C.algebraMap_germ_eq_germToFunctionField hxU] using hc
    rw [(zeroSchemeIdeal (s - t)).stalkIdeal_eq_map_ideal x.val U hxU,
      ((hL.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq (s - t)).2 U τ).1,
      Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      coeff_sub, map_sub]
    simpa only [ha, hb] using hmem
  · rw [I.stalkIdeal_eq_top_of_notMem_support hy]
    exact le_top

end AlgebraicCurve.CurveModel
