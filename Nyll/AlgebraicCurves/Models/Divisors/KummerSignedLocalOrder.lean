/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierGeneratorOrder
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenPlaceTransport
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.SchemeTheory.Morphisms.AppLECongr
public import Mathlib.Data.ZMod.Basic

/-! # The order of a native signed root equation at an omitted Cartier point -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AlgebraicCurve

/-- A change by a nonzero nth power preserves the root equation's order modulo n. -/
theorem Place.ord_zmod_eq_of_eq_pow_mul
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
    (n : ℕ) (a b : F) (c : Fˣ) (ha : a ≠ 0) (h : a = (c : F) ^ n * b) :
    (v.ord a : ZMod n) = (v.ord b : ZMod n) := by
  have hb : b ≠ 0 := by
    intro hz
    exact ha (h.trans (by rw [hz, mul_zero]))
  rw [h, v.ord_mul (pow_ne_zero _ c.ne_zero) hb, ← zpow_natCast, v.ord_zpow,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]

end AlgebraicCurve

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]
variable (M : CurveModel K F) {X : Scheme.{u}} [IsIntegral X]
variable (j : X ⟶ M.C) [IsOpenImmersion j]

/-- If the punctured chart equation is the ratio of the two specified affine Cartier
coefficients, its generic radicand has order equal to the difference of actual Cartier
multiplicities at the closed point. -/
theorem ord_signedRootEquation_of_affineGenerators
    (P Q : M.C.IdealSheafData) (hP : P.IsInvertible) (hQ : Q.IsInvertible)
    (U : M.C.affineOpens) [Nonempty U.val] [Nonempty (j ⁻¹ᵁ U.val)]
    (x : closedPoints M.C) (hx : x.val ∈ U.val)
    (bP bQ : Γ(M.C, U.val)) (eqP : P.ideal U = Ideal.span {bP})
    (eqQ : Q.ideal U = Ideal.span {bQ})
    (a : Γ(X, j ⁻¹ᵁ U.val)) (ha : a * j.app U.val bP = j.app U.val bQ) :
    (M.placeOfPoint x).ord
      ((M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion).symm
        (X.germToFunctionField (j ⁻¹ᵁ U.val) a)) =
      (M.cartierMultiplicity Q hQ x : ℤ) - (M.cartierMultiplicity P hP x : ℤ) := by
  let hj : DenseRange j := j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j
  let E := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
  let s := M.C.presheaf.germ U.val x.val hx
  let G : Γ(X, j ⁻¹ᵁ U.val) →+* F := E.symm.toRingHom.comp
    (X.germToFunctionField (j ⁻¹ᵁ U.val)).hom
  let h : Γ(M.C, U.val) →+* F := M.ffEquiv.symm.toRingHom.comp (M.C.germToFunctionField U.val).hom
  have hApp (b : Γ(M.C, U.val)) : G (j.app U.val b) = h b := by
    apply E.injective
    change E (E.symm (X.germToFunctionField (j ⁻¹ᵁ U.val) (j.app U.val b))) =
      j.denseFieldMap hj (M.ffEquiv (M.ffEquiv.symm (M.C.germToFunctionField U.val b)))
    rw [E.apply_symm_apply, M.ffEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun (j.functionFieldMap_comp_germToFunctionField hj U.val) b).symm
  have hs (I : M.C.IdealSheafData) (b : Γ(M.C, U.val)) (hb : I.ideal U = Ideal.span {b}) :
      I.stalkIdeal x.val = Ideal.span {s b} := by
    rw [I.stalkIdeal_eq_map_ideal x.val U hx, hb, Ideal.map_span, Set.image_singleton]
  have hn : h bP ≠ 0 := by
    have h0 := M.stalkGenerator_function_ne_zero P hP x (s bP) (hs P bP eqP)
    change M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField
      (M.C.presheaf.germ U.val x.val hx bP)) ≠ 0 at h0
    rw [M.C.algebraMap_germ_eq_germToFunctionField hx] at h0
    exact h0
  have hmul := congrArg G ha
  rw [map_mul, hApp, hApp] at hmul
  have hA : G a = h bQ / h bP := (eq_div_iff hn).mpr hmul
  have ho := M.ord_stalkGenerator_ratio Q hQ P hP x (s bQ) (s bP)
    (hs Q bQ eqQ) (hs P bP eqP)
  change (M.placeOfPoint x).ord
    (M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField
      (M.C.presheaf.germ U.val x.val hx bQ)) /
      M.ffEquiv.symm (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField
        (M.C.presheaf.germ U.val x.val hx bP))) = _ at ho
  rw [M.C.algebraMap_germ_eq_germToFunctionField hx,
    M.C.algebraMap_germ_eq_germToFunctionField hx] at ho
  change (M.placeOfPoint x).ord (G a) = _
  rw [hA]
  exact ho

/-- Any actual base-change square carries the original signed chart equation to the
corresponding punctured geometric fibre. Its signed order is the difference of the
base-changed Cartier multiplicities. The base-change chart may be shrunk on the fibre. -/
theorem ord_signedRootEquation_baseChange
    {T U₀ : Scheme.{u}} (puncture : U₀ ⟶ T) (closedFibre : M.C ⟶ T)
    (openFibre : X ⟶ U₀) (hcomm : openFibre ≫ puncture = j ≫ closedFibre)
    (P Q : T.IdealSheafData)
    (hP : (P.comap closedFibre).IsInvertible) (hQ : (Q.comap closedFibre).IsInvertible)
    (V₀ : T.affineOpens) (V : M.C.affineOpens) (hV : V.val ≤ closedFibre ⁻¹ᵁ V₀.val)
    [Nonempty V.val] [Nonempty (j ⁻¹ᵁ V.val)] (x : closedPoints M.C) (hx : x.val ∈ V.val)
    (bP bQ : Γ(T, V₀.val)) (eqP : P.ideal V₀ = Ideal.span {bP}) (eqQ : Q.ideal V₀ = Ideal.span {bQ})
    (a : Γ(U₀, puncture ⁻¹ᵁ V₀.val)) (ha : a * puncture.app V₀.val bP = puncture.app V₀.val bQ) :
    let W := j ⁻¹ᵁ V.val
    let hW : W ≤ openFibre ⁻¹ᵁ puncture ⁻¹ᵁ V₀.val := by
      rw [← Scheme.Hom.comp_preimage, hcomm, Scheme.Hom.comp_preimage]
      exact (Opens.map j.base).monotone hV
    let g := openFibre.appLE (puncture ⁻¹ᵁ V₀.val) W hW
    (M.placeOfPoint x).ord
      ((M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion).symm
        (X.germToFunctionField W (g a))) =
      (M.cartierMultiplicity (Q.comap closedFibre) hQ x : ℤ) -
        (M.cartierMultiplicity (P.comap closedFibre) hP x : ℤ) := by
  intro W hW g
  let c := closedFibre.appLE V₀.val V.val hV
  have hc : puncture.app V₀.val ≫ g = c ≫ j.app V.val := by
    symm
    calc
      _ = (j ≫ closedFibre).appLE V₀.val W ((Opens.map j.base).monotone hV) := by
        change closedFibre.appLE V₀.val V.val hV ≫ j.app V.val = _
        rw [j.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      _ = (openFibre ≫ puncture).appLE V₀.val W hW :=
        Scheme.Hom.appLE_congr_hom hcomm.symm V₀.val W _ _
      _ = _ := Scheme.Hom.comp_appLE _ _ _ _ _
  have hc' (b : Γ(T, V₀.val)) : g (puncture.app V₀.val b) = j.app V.val (c b) :=
    ConcreteCategory.congr_hom hc b
  have hmul := congrArg g.hom ha
  rw [map_mul, hc', hc'] at hmul
  have hGen (I : T.IdealSheafData) (b : Γ(T, V₀.val)) (hb : I.ideal V₀ = Ideal.span {b}) :
      (I.comap closedFibre).ideal V = Ideal.span {c b} := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE I closedFibre V₀ V hV, hb, Ideal.map_span,
      Set.image_singleton]
  exact M.ord_signedRootEquation_of_affineGenerators j _ _ hP hQ V x hx
    (c bP) (c bQ) (hGen P bP eqP) (hGen Q bQ eqQ) (g a) hmul

end AlgebraicCurve.CurveModel
