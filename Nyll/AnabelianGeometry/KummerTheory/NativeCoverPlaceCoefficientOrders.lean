module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.LiteralCoverConstantPlaces
public import Nyll.AlgebraicCurves.Places.Restriction.PlaceChartRestrictionSquare
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncRationalPlaceIntegralBase

/-! # Native arithmetic and geometric covering places at one root label -/

public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.propDecidable Polynomial.algebra

/-- The original arithmetic place below a geometric place is determined by
its normalized order. This identifies literal root labels with chart choices. -/
theorem ratFuncPlace_eq_of_shared_constantOrders
    {k κ : Type} [Field k] [Field κ] [Algebra k κ]
    (v v' : Place k (RatFunc k)) (w : Place κ (RatFunc κ))
    (h : ∀ x : RatFunc k, w.ord (algebraMap (RatFunc k) (RatFunc κ) x) = v.ord x)
    (h' : ∀ x : RatFunc k, w.ord (algebraMap (RatFunc k) (RatFunc κ) x) = v'.ord x) :
    v = v' :=
  Place.ext ((ratFunc_place_comap_eq_of_ord_eq v w h).symm.trans
    (ratFunc_place_comap_eq_of_ord_eq v' w h'))

/-- A finite coordinate or infinity has the same normalized order in the two
literal charts, via the original coefficient map. -/
theorem rationalPlace_chart_constantOrders
    {k κ F E : Type} [Field k] [Field κ] [Algebra k κ]
    [Algebra.IsAlgebraic k κ] [Algebra.IsSeparable k κ]
    [Field F] [Field E] [Algebra k F] [Algebra κ E]
    (c : RatFunc k ≃ₐ[k] F) (C : RatFunc κ ≃ₐ[κ] E) (f : F →+* E)
    (hc : C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) = f.comp c.toRingHom)
    (a : Option k) :
    ∀ x : F,
      (Place.congrRingEquiv C.toRingEquiv C.commutes
        (ofOption κ (a.map (algebraMap k κ)))).ord (f x) =
      (Place.congrRingEquiv c.toRingEquiv c.commutes (ofOption k a)).ord x := by
  intro x
  obtain ⟨u, rfl⟩ := c.surjective x
  have hu : C (algebraMap (RatFunc k) (RatFunc κ) u) = f (c u) :=
    DFunLike.congr_fun hc u
  let p := ofOption k a
  let q := ofOption κ (a.map (algebraMap k κ))
  have hq : q.ord (algebraMap (RatFunc k) (RatFunc κ) u) = p.ord u := by
    cases a with
    | none => exact ratFunc_constantExtension_placeInfty_orders u
    | some b => exact ratFunc_constantExtension_placeOfPoint_orders b u
  exact (congrArg (Place.congrRingEquiv C.toRingEquiv C.commutes q).ord hu.symm).trans
    ((Place.ord_congrRingEquiv C.toRingEquiv C.commutes q _).trans
      (hq.trans (Place.ord_congrRingEquiv c.toRingEquiv c.commutes p u).symm))

/-- The actual arithmetic or geometric extending place with this label lies
over its power label, including the zero and infinite cusps. -/
theorem cyclicCover_chart_place_restrict_label
    {k F L : Type} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [FiniteDimensional F L]
    (c : RatFunc k ≃ₐ[k] F) (C : RatFunc k ≃ₐ[k] L) (n : ℕ+) (r : Option k)
    (hC : ∀ f, C.symm (algebraMap F L (c f)) = ratFuncPowerHom k n n.pos f) :
    (Place.congrRingEquiv C.toRingEquiv C.commutes (ofOption k r)).restrict F =
      Place.congrRingEquiv c.toRingEquiv c.commutes (ofOption k (r.map (· ^ (n : ℕ)))) := by
  let φ := ratFuncPowerHom k n n.pos
  have hp : ∀ f, C (φ f) = algebraMap F L (c f) := fun f =>
    (congrArg C (hC f).symm).trans (C.apply_symm_apply _)
  apply Place.congrRingEquiv_restrict_eq_of_fieldSquare c C φ
    (ratFuncPowerHom_isIntegral k n n.pos) hp
  cases r with
  | none => exact ratFuncPower_restrict_placeInfty n n.pos
  | some a => exact ratFuncPower_restrict_placeOfPoint n n.pos a

end AnabelianGeometry.KummerTheory
