/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RationalPresentationGlobalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RationalSectionPresentationRatio
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealDivisorRangeInvModuleEqLSpaceOn
public import Nyll.AlgebraicCurves.Models.Divisors.CartierGeneratorOrder
public import Nyll.AlgebraicCurves.Models.Divisors.CartierModulus
public import Nyll.AlgebraicCurves.Places.Restriction.PlaceEquivOrdEqEllMapDomainEq
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions

/-! # A prescribed rational function with a Cartier pole bound gives an actual section -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Scheme.Modules
open AlgebraicCurves.Geometry.Sheaves.Proofs
  Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- A nonzero rational function with the actual Cartier pole bound lifts to an
actual global inverse-ideal section. Every affine frame computes the prescribed function. -/
theorem exists_section_of_cartier_pole_bound
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) (J : M.C.IdealSheafData) (hJ : J.IsInvertible)
    (f : F) (hf : f ≠ 0)
    (hpole : ∀ w : Place K F, 0 ≤ w.ord f + (M.cartierModulus J hJ w : ℤ)) :
    ∃ s : 𝟙_ M.C.Modules ⟶ J.invModule, s ≠ 0 ∧
      ∀ (U : M.C.affineOpens) [Nonempty U.val]
        (τ : J.invModule.restrict U.val.ι ≅ 𝟙_ (U.val : Scheme.{u}).Modules),
        f = M.ffEquiv.symm (M.C.germToFunctionField U.val (coeff s U.val τ.hom)) /
          M.ffEquiv.symm (M.C.germToFunctionField U.val
            (coeff J.invModuleSection U.val τ.hom)) := by
  classical
  let := M.functionFieldAlgebra
  obtain ⟨E, φ, ⟨hnat, hsmul, hinj, hrange, _horder⟩, hc₀, hpin⟩ :=
    Scheme.IdealSheafData.IsInvertible.exists_divisor_range_invModule_eq_lSpaceOn M.toBase hJ
  let c₀ := φ ⊤ (J.invModuleSection.app ⊤ (toUnitSection ⊤ 1))
  have hc : c₀ ≠ 0 := hc₀
  obtain ⟨π, hπrange, hπord, _hπdeg, _hπell, _hπdegree, _hπprincipal⟩ :=
    exists_placeEquiv_ord_eq_and_ell_mapDomain_eq M.ffAlgEquiv
  have hcoeff (w : Place K F) :
      E (π w) + (π w).ord c₀ = (M.cartierModulus J hJ w : ℤ) := by
    let x := M.placeEquiv.symm w
    have hwx : M.placeOfPoint x = w := M.placeEquiv.apply_symm_apply w
    have hr : (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField).range =
        (π w).toValuationSubring.toSubring := by
      rw [← hwx]
      exact transportedPlace_stalkRange M π hπrange x
    obtain ⟨U, r, hxr, g, _hg, hJg⟩ := hJ x.val
    let V : M.C.affineOpens := M.C.affineBasicOpen r
    have hVx : x.val ∈ V.val := hxr
    let : Nonempty V.val := ⟨⟨x.val, hVx⟩⟩
    have hcE := hpin V.val V.property g x.val hVx x.property hJg (π w) hr
    have hgord : (π w).ord (algebraMap Γ(M.C, V.val) M.C.functionField g) =
        w.ord (M.ffEquiv.symm (M.C.germToFunctionField V.val g)) := by
      change (π w).ord (M.C.germToFunctionField V.val g) = _
      simpa only [M.ffAlgEquiv_apply, RingEquiv.apply_symm_apply] using
        hπord w (M.ffEquiv.symm (M.C.germToFunctionField V.val g))
    have ho := M.ord_affineGenerator J hJ V.val V.property g hJg x hVx
    rw [hwx] at ho
    exact hcE.trans (hgord.trans ho)
  have hf' : M.ffEquiv f ≠ 0 := fun h => hf
    (M.ffEquiv.injective (h.trans (map_zero M.ffEquiv).symm))
  let value := M.ffEquiv f * c₀
  have hvalue_ne : value ≠ 0 := mul_ne_zero hf' hc
  have hlocal (U : M.C.Opens) (hU : IsAffineOpen U) (hUne : Nonempty U) :
      value ∈ Set.range (φ U) := by
    rw [hrange U hU hUne]
    intro v _hv
    obtain ⟨w, rfl⟩ := π.surjective v
    apply (π w).adicValuation_le_exp_iff.mpr
    right
    have ho : (π w).ord value = w.ord f + (π w).ord c₀ :=
      ((π w).ord_mul hf' hc).trans
        (congrArg (· + (π w).ord c₀) (hπord w f))
    have hb := hpole w
    have he := hcoeff w
    omega
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_globalSection_of_affine_mem_range
    J.invModule φ hnat hinj value hlocal
  have hsne : s ≠ 0 := by
    intro hz
    have h := hs
    rw [hz, Scheme.Modules.Hom.zero_app] at h
    change φ ⊤ 0 = value at h
    rw [map_zero] at h
    exact hvalue_ne h.symm
  refine ⟨s, hsne, ?_⟩
  intro U hU τ
  have hq : φ ⊤ (s.app ⊤ (toUnitSection ⊤ 1)) / c₀ = M.ffEquiv f :=
    (congrArg (· / c₀) hs).trans (mul_div_cancel_right₀ _ hc)
  have hr := Scheme.Modules.presentation_ratio_eq_coeff_ratio J.invModule φ hnat hsmul hinj
    s J.invModuleSection U τ
  have he : M.ffEquiv f = M.C.germToFunctionField U.val (coeff s U.val τ.hom) /
      M.C.germToFunctionField U.val (coeff J.invModuleSection U.val τ.hom) := hq.symm.trans hr
  exact (M.ffEquiv.symm_apply_apply f).symm.trans
    ((congrArg M.ffEquiv.symm he).trans (map_div₀ M.ffEquiv.symm _ _))

end AlgebraicCurve.CurveModel
