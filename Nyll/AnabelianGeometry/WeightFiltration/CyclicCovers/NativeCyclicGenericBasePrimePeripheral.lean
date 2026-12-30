module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OriginalRationalPrimePeripheralImage
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FieldChartNativePeripheral

/-! # Native arithmetic cusp groups at the same translated geometric prime -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory
open EtaleFundamentalGroups.Inertia
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Polynomial.algebra normalizationCommAlgGaloisAction
  placeBaseAmbientAlgebra placeBaseAmbientTower

local instance (priority := 2000) nativeBaseRatFuncSMul
    {R K : Type*} [CommSemiring R] [Field K] [Algebra R (RatFunc K)] :
    SMul R (RatFunc K) :=
  (inferInstance : Algebra R (RatFunc K)).toSMul

private theorem fieldCoordinate_prime_with_originalInertia
    {k F L Ω : Type} {G : Type*} [Field k] [Field F] [Field L] [Field Ω] [Group G]
    [Algebra k F] [Algebra k L] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsSepClosure F Ω] [IsSepClosure L Ω]
    (C : F ≃ₐ[k] L) (hC : ∀ a, C a = algebraMap F L a) (W : Place k F)
    (mF : Gal(Ω/F) →* G) (mL : Gal(Ω/L) →* G)
    (hm : mF.comp (AlgEquiv.restrictScalarsHom F) = mL) :
    let w := Place.congrRingEquiv C.toRingEquiv C.commutes W
    ∀ (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)), R.IsMaximal →
      ∃ Q : Ideal (normalizationCommAlgCat W.toValuationSubring Ω),
        Q.IsMaximal ∧
        NormalizationPrimeContractsAlongAmbient Q R ∧ NormalizationPrimeContractsAlongAmbient R Q ∧
        (Q.inertia Gal(Ω/F)).map mF = (R.inertia Gal(Ω/L)).map mL := by
  intro w R hR
  obtain ⟨Q, hQ, hQR, hRQ⟩ := exists_fieldCoordinate_originalPrime_ambient C hC W R hR
  let : Q.IsMaximal := hQ
  obtain ⟨R', _, hR'Q, hR'I, _⟩ :=
    exists_fieldCoordinate_normalizationPrime_same_peripheral C hC W Q mF mL hm
  have hRR' : R' = R := NormalizationPrimeContractsAlongAmbient.unique hR'Q hRQ
  exact ⟨Q, hQ, hQR, hRQ, hR'I.trans (congrArg (fun q =>
    (q.inertia Gal(Ω/L)).map mL) hRR')⟩

/-- Arithmetic inertia and decomposition at a prime contracting the
specified geometric prime in the same ambient field. -/
def NativeArithmeticPrimePeripheral
    {k κ Ω F L : Type} {P : Type*} [Field k] [Field κ] [Field Ω] [Field F] [Field L]
    [Algebra k F] [Algebra κ L] [Algebra F Ω] [Algebra L Ω] [IsGalois F Ω] [Group P]
    (v : Place k F) (w : Place κ L)
    [Algebra v.toValuationSubring Ω] [Algebra w.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω]
    (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω))
    (m : Gal(Ω/F) →* P) (I : Subgroup P) : Prop :=
  ∃ S : Ideal (normalizationCommAlgCat v.toValuationSubring Ω),
    S.IsMaximal ∧ NormalizationPrimeContractsAlongAmbient S R ∧
    (S.inertia Gal(Ω/F)).map m = I ∧
    (MulAction.stabilizer Gal(Ω/F) S).map m = Subgroup.normalizer (I : Set P)

/-- The original arithmetic base group at the translated geometric prime is
calculated in the native function field. The same arithmetic prime contracts
the prescribed geometric one through their actual ambient values. -/
theorem rationalPlace_nativeModel_retained_peripheral
    {k κ Ω : Type} [Field k] [Field κ] [Field Ω] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed Ω]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [Algebra k X.functionField] [Algebra κ Y.functionField]
    [Algebra (RatFunc k) X.functionField] [Algebra (RatFunc κ) Y.functionField]
    [Algebra (RatFunc k) Ω] [Algebra (RatFunc κ) Ω]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    [IsScalarTower (RatFunc k) (RatFunc κ) Ω]
    [IsScalarTower (RatFunc k) X.functionField Ω]
    [IsScalarTower (RatFunc κ) Y.functionField Ω]
    [Algebra k Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsScalarTower κ (RatFunc κ) Ω]
    [IsSepClosure (RatFunc k) Ω] [IsSepClosure (RatFunc κ) Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosure Y.functionField Ω]
    (c : RatFunc k ≃ₐ[k] X.functionField) (C : RatFunc κ ≃ₐ[κ] Y.functionField)
    (hc : ∀ a, c a = algebraMap (RatFunc k) X.functionField a)
    (hC : ∀ a, C a = algebraMap (RatFunc κ) Y.functionField a)
    (V : Place k (RatFunc k)) (hV : V.IsRational) (W : Place κ (RatFunc κ))
    (hord : ∀ a, W.ord (algebraMap (RatFunc k) (RatFunc κ) a) = V.ord a)
    (b : Y ⟶ X) (f : X ⟶ Spec (.of k))
    (jF : Spec (.of (RatFunc k)) ⟶ X) (jG : Spec (.of (RatFunc κ)) ⟶ Y)
    (hx : ξ (RatFunc k)Ω ≫ jF = X.genericExtensionMorphism Ω)
    (hy : ξ (RatFunc κ)Ω ≫ jG = Y.genericExtensionMorphism Ω)
    (hb : Y.genericExtensionMorphism Ω ≫ b = X.genericExtensionMorphism Ω)
    (hbase : X.genericExtensionMorphism Ω ≫ f = ξ k Ω)
    {G P : Type*} [Group G] [Group P]
    (m : π₁ᵉᵗ(X.genericExtensionMorphism Ω) →* P)
    (n : π₁ᵉᵗ(Y.genericExtensionMorphism Ω) →* G) (i : G →* P) (π : P →* Gal(κ/k))
    (hm : ∀ a, π (m a) = arithmeticFundamentalGroupHom k κ f (X.genericExtensionMorphism Ω) a)
    (hi : Function.Injective i) (hexact : i.range = π.ker)
    (hinc : ∀ a, m (pointedFundamentalGroupHom b (Y.genericExtensionMorphism Ω)
      (X.genericExtensionMorphism Ω) hb a) = i (n a))
    (I : Subgroup G) (hI : Subgroup.normalizer (I : Set G) = I) :
    let v := Place.congrRingEquiv c.toRingEquiv c.commutes V
    let w := Place.congrRingEquiv C.toRingEquiv C.commutes W
    ∀ (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)), R.IsMaximal →
      (R.inertia Gal(Ω/Y.functionField)).map
        (n.comp (absoluteGenericGaloisToFundamentalGroup Y Ω)) = I →
      NativeArithmeticPrimePeripheral v w R
        (m.comp (absoluteGenericGaloisToFundamentalGroup X Ω)) (I.map i) := by
  intro v w R hR hGeo
  let x := X.genericExtensionMorphism Ω
  let y := Y.genericExtensionMorphism Ω
  let tF := pointedFundamentalGroupHom (𝟙 X) (ξ (RatFunc k) Ω ≫ jF) x
    ((Category.comp_id _).trans hx)
  let tG := pointedFundamentalGroupHom (𝟙 Y) (ξ (RatFunc κ) Ω ≫ jG) y
    ((Category.comp_id _).trans hy)
  let ρF := tF.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω jF).toMonoidHom
  let ρG := tG.toMonoidHom.comp (fieldSourceAbsoluteGaloisHom (RatFunc κ) Ω jG).toMonoidHom
  let ρX := absoluteGenericGaloisToFundamentalGroup X Ω
  let ρY := absoluteGenericGaloisToFundamentalGroup Y Ω
  have hfm : ρF.comp (AlgEquiv.restrictScalarsHom (RatFunc k)) = ρX :=
    fieldSourceAbsoluteGaloisHom_chart_to_native (RatFunc k) Ω X jF hx
  have hgm : ρG.comp (AlgEquiv.restrictScalarsHom (RatFunc κ)) = ρY :=
    fieldSourceAbsoluteGaloisHom_chart_to_native (RatFunc κ) Ω Y jG hy
  obtain ⟨Q, hQ, hQR, hRQ, hIChart⟩ :=
    fieldCoordinate_prime_with_originalInertia C hC W ρG ρY hgm R hR
  let : Q.IsMaximal := hQ
  have hQGeo : ((Q.inertia Gal(Ω/RatFunc κ)).map ρG).map n = I :=
    (congrArg (fun S : Subgroup π₁ᵉᵗ(y) => S.map n) hIChart).trans
      ((Subgroup.map_map _ _ _).trans hGeo)
  let e := ratFuncRationalPlaceNormalizationEquiv V hV W hord (Ω := Ω)
  let Qa : Ideal (normalizationCommAlgCat V.toValuationSubring Ω) := Q.comap e.symm.toRingHom
  have hQa := ratFunc_rationalPlace_normalization_inertia_of_geometric V hV W hord Q
  let : Qa.IsMaximal := hQa.1
  obtain ⟨hIa, hDa⟩ := originalRationalPrime_retained_peripheral V hV W hord Q
    b f jF jG x y hx hy hb hbase m n i π hm hi hexact hinc I hI hQGeo
  have hfm' : (m.comp ρF).comp (AlgEquiv.restrictScalarsHom (RatFunc k)) = m.comp ρX := by
    rw [MonoidHom.comp_assoc, hfm]
  obtain ⟨S, hS, hSQa, hSI, hSD⟩ :=
    exists_fieldCoordinate_normalizationPrime_same_peripheral c hc V Qa (m.comp ρF)
      (m.comp ρX) hfm'
  have hQaR : NormalizationPrimeContractsAlongAmbient Qa R :=
    hQa.2.1.trans hQR hRQ
  exact ⟨S, hS, hSQa.trans hQaR (hRQ.trans hQa.2.2.1 hQa.2.1),
    hSI.symm.trans hIa, hSD.symm.trans hDa⟩

end AnabelianGeometry.WeightFiltration
