module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.RatFuncRationalCuspInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspAmbientContraction
public import Nyll.EtaleFundamentalGroups.Inertia.FieldChartPointedAbsolute

/-! # Original arithmetic cusps below the same chosen geometric prime -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open AnabelianGeometry.KummerTheory
open scoped RatFunc

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationCommAlgGaloisAction Polynomial.algebra

local instance (priority := 2000) cuspPrimeRatFuncSMul
    {R K : Type*} [CommSemiring R] [Field K] [Algebra R (RatFunc K)] :
    SMul R (RatFunc K) :=
  (inferInstance : Algebra R (RatFunc K)).toSMul

/-- Contracting the given geometric normalization prime retains the exact
arithmetic cusp and its actual inertia image under scalar restriction. -/
theorem ratFunc_rationalPlace_normalization_inertia_of_geometric
    {k κ Ω : Type u} [Field k] [Field κ] [Field Ω]
    [Algebra k κ] [Algebra (RatFunc k) Ω] [Algebra (RatFunc κ) Ω]
    [IsScalarTower (RatFunc k) (RatFunc κ) Ω]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (V : Place k (RatFunc k)) (hV : V.IsRational) (W : Place κ (RatFunc κ))
    (hord : ∀ x : RatFunc k,
      W.ord (algebraMap (RatFunc k) (RatFunc κ) x) = V.ord x)
    [Algebra V.toValuationSubring Ω] [Algebra W.toValuationSubring Ω]
    [IsScalarTower V.toValuationSubring (RatFunc k) Ω]
    [IsScalarTower W.toValuationSubring (RatFunc κ) Ω]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsScalarTower κ (RatFunc κ) Ω]
    [IsGalois (RatFunc k) Ω] [Algebra.IsAlgebraic (RatFunc κ) Ω]
    (Q : Ideal (normalizationCommAlgCat W.toValuationSubring Ω)) [hQmax : Q.IsMaximal] :
    let e := ratFuncRationalPlaceNormalizationEquiv V hV W hord (Ω := Ω)
    let Qa : Ideal (normalizationCommAlgCat V.toValuationSubring Ω) := Q.comap e.symm.toRingHom
    Qa.IsMaximal ∧ NormalizationPrimeContractsAlongAmbient Qa Q ∧
      NormalizationPrimeContractsAlongAmbient Q Qa ∧
      (Q.inertia Gal(Ω/RatFunc κ)).map (AlgEquiv.restrictScalarsHom (RatFunc k)) =
        Qa.inertia Gal(Ω/RatFunc k) := by
  intro e Qa
  have hmax : Qa.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective (H := hQmax)
  let : Qa.IsMaximal := hmax
  have hQ : Qa.comap e.toRingHom = Q := by
    ext x
    change e.symm (e x) ∈ Q ↔ x ∈ Q
    rw [e.symm_apply_apply]
  have hI := (ratFunc_rationalPlace_normalization_inertia_image V hV W hord Qa).2
  rw [hQ] at hI
  let : Algebra V.toValuationSubring W.toValuationSubring :=
    (ratFuncPlaceExtensionRingHom V W hord).toAlgebra
  let : Algebra.IsIntegral V.toValuationSubring W.toValuationSubring :=
    ratFunc_rationalPlace_extension_isIntegral V hV W hord
  let : IsScalarTower V.toValuationSubring W.toValuationSubring Ω :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsScalarTower.algebraMap_apply V.toValuationSubring (RatFunc k) Ω a).trans
        ((IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc κ) Ω a.val).trans
          (IsScalarTower.algebraMap_apply W.toValuationSubring (RatFunc κ) Ω
            (ratFuncPlaceExtensionRingHom V W hord a)).symm)
  have hc (a : normalizationCommAlgCat V.toValuationSubring Ω) :
      normalizationCommAlgInclusion W.toValuationSubring Ω (e.symm a) =
        normalizationCommAlgInclusion V.toValuationSubring Ω a := by
    have h := normalizationIntegralBaseRingEquiv_toAmbient
      V.toValuationSubring W.toValuationSubring Ω (e.symm a)
    change (e (e.symm a)).val = (e.symm a).val at h
    exact h.symm.trans (congrArg Subtype.val (e.apply_symm_apply a))
  have hce (a : normalizationCommAlgCat W.toValuationSubring Ω) :
      normalizationCommAlgInclusion V.toValuationSubring Ω (e a) =
        normalizationCommAlgInclusion W.toValuationSubring Ω a :=
    normalizationIntegralBaseRingEquiv_toAmbient V.toValuationSubring W.toValuationSubring Ω a
  refine ⟨hmax, normalizationPrimeContractsAlongAmbient_comap e.symm.toRingHom hc Q,
    hQ ▸ normalizationPrimeContractsAlongAmbient_comap e.toRingHom hce Qa, ?_⟩
  let R := integralClosure W.toValuationSubring Ω
  let P : Ideal R := Q
  have hraw : Q.inertia Gal(Ω/RatFunc κ) = P.inertia Gal(Ω/RatFunc κ) := by
    have helem (σ : Gal(Ω/RatFunc κ)) (a : R) :
        (show R from σ • (show normalizationCommAlgCat W.toValuationSubring Ω from a)) =
          σ • a := by
      have hnat := normalizationCommAlg_smul_eq_galRestrict σ
        (show normalizationCommAlgCat W.toValuationSubring Ω from a)
      exact hnat.trans (Subtype.ext
        (algebraMap_galRestrict_apply W.toValuationSubring (K := RatFunc κ) (L := Ω) (B := R)
          σ a))
    apply Subgroup.ext
    intro σ
    constructor
    · intro h a
      have hq := h (show normalizationCommAlgCat W.toValuationSubring Ω from a)
      exact (Iff.of_eq (congrArg (fun z : R => z - a ∈ P) (helem σ a))).mp hq
    · intro h a
      let ar : R := a
      have hp := h ar
      exact (Iff.of_eq (congrArg (fun z : R => z - ar ∈ P) (helem σ ar))).mpr hp
  rw [hraw]
  exact hI

/-- The same geometric prime gives its actual arithmetic inertia image at
the original arithmetic-geometric point square. -/
theorem ratFunc_rationalPlace_pointedInertia_of_geometric
    {k κ Ω : Type u} [Field k] [Field κ] [Field Ω] [Algebra k κ]
    [Algebra (RatFunc k) Ω] [Algebra (RatFunc κ) Ω]
    [IsScalarTower (RatFunc k) (RatFunc κ) Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
    (V : Place k (RatFunc k)) (hV : V.IsRational) (W : Place κ (RatFunc κ))
    (hord : ∀ x : RatFunc k,
      W.ord (algebraMap (RatFunc k) (RatFunc κ) x) = V.ord x)
    [Algebra V.toValuationSubring Ω] [Algebra W.toValuationSubring Ω]
    [IsScalarTower V.toValuationSubring (RatFunc k) Ω]
    [IsScalarTower W.toValuationSubring (RatFunc κ) Ω]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsScalarTower κ (RatFunc κ) Ω]
    [IsSepClosure (RatFunc k) Ω] [IsSepClosure (RatFunc κ) Ω] [IsSepClosed Ω]
    (Q : Ideal (normalizationCommAlgCat W.toValuationSubring Ω)) [Q.IsMaximal]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (jF : Spec (.of (RatFunc k)) ⟶ X) (jL : Spec (.of (RatFunc κ)) ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hx : ξ (RatFunc k) Ω ≫ jF = x) (hy : ξ (RatFunc κ) Ω ≫ jL = y) (h : y ≫ f = x) :
    let e := ratFuncRationalPlaceNormalizationEquiv V hV W hord (Ω := Ω)
    let Qa : Ideal (normalizationCommAlgCat V.toValuationSubring Ω) := Q.comap e.symm.toRingHom
    let tF := pointedFundamentalGroupHom (𝟙 X) (ξ (RatFunc k) Ω ≫ jF) x
      ((Category.comp_id (ξ (RatFunc k) Ω ≫ jF)).trans hx)
    let tL := pointedFundamentalGroupHom (𝟙 Y) (ξ (RatFunc κ) Ω ≫ jL) y
      ((Category.comp_id (ξ (RatFunc κ) Ω ≫ jL)).trans hy)
    let mF := tF.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω jF).toMonoidHom
    let mL := tL.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom (RatFunc κ) Ω jL).toMonoidHom
    let inc := (pointedFundamentalGroupHom f y x h).toMonoidHom
    ((Q.inertia Gal(Ω/RatFunc κ)).map mL).map inc = (Qa.inertia Gal(Ω/RatFunc k)).map mF := by
  intro e Qa tF tL mF mL inc
  have hi := (ratFunc_rationalPlace_normalization_inertia_of_geometric V hV W hord Q).2.2.2
  have hm := fieldSourceAbsoluteGaloisHom_transport_restriction
    (RatFunc k) (RatFunc κ) Ω f jF jL x y hx hy h
  change mF.comp (AlgEquiv.restrictScalarsHom (RatFunc k)) = inc.comp mL at hm
  rw [Subgroup.map_map, ← hm, ← Subgroup.map_map, hi]

end EtaleFundamentalGroups.Inertia
