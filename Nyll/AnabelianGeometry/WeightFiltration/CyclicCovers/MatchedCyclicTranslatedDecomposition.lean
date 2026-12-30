module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.OriginalRationalPrimePeripheralImage
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedCoverPeripheralConjugacy
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseDecomposition

/-! # The arithmetic decomposition at the same translated cover prime -/

public section

noncomputable section

open AlgebraicCurve EtaleFundamentalGroups.Inertia SchemeTheory AnabelianGeometry.KummerTheory
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction Polynomial.algebra

local instance (priority := 2000) cyclicPrimeTranslationSMulRatFunc
    {R K : Type*} [CommSemiring R] [Field K] [Algebra R (RatFunc K)] :
    SMul R (RatFunc K) := (inferInstance : Algebra R (RatFunc K)).toSMul

section Contraction

variable
    {k κ Ω : Type} [Field k] [Field κ] [Field Ω] [Algebra k κ]
    [Algebra (RatFunc k) Ω] [Algebra (RatFunc κ) Ω] [IsScalarTower (RatFunc k) (RatFunc κ) Ω]
    [IsAlgClosed κ] [IsAlgClosure k κ]
    (V : Place k (RatFunc k)) (hV : V.IsRational) (W : Place κ (RatFunc κ))
    (hord : ∀ x : RatFunc k, W.ord (algebraMap (RatFunc k) (RatFunc κ) x) = V.ord x)
    [Algebra V.toValuationSubring Ω] [Algebra W.toValuationSubring Ω]
    [IsScalarTower V.toValuationSubring (RatFunc k) Ω]
    [IsScalarTower W.toValuationSubring (RatFunc κ) Ω]
    [IsSepClosure (RatFunc k) Ω] [IsSepClosure (RatFunc κ) Ω]

/-- Contracting a translate of the native geometric cusp prime gives
the translate of the original arithmetic cusp prime by the same automorphism. -/
theorem ratFunc_rationalPlace_contraction_smul
    (Q : Ideal (normalizationCommAlgCat W.toValuationSubring Ω)) (σ : Gal(Ω/RatFunc κ)) :
    let e : normalizationCommAlgCat W.toValuationSubring Ω ≃+*
        normalizationCommAlgCat V.toValuationSubring Ω :=
      ratFuncRationalPlaceNormalizationEquiv V hV W hord (Ω := Ω)
    (σ • Q).comap e.symm.toRingHom = σ.restrictScalars (RatFunc k) • Q.comap e.symm.toRingHom := by
  intro e
  let A := V.toValuationSubring
  let B := W.toValuationSubring
  let : Algebra A B := (ratFuncPlaceExtensionRingHom V W hord).toAlgebra
  let : Algebra.IsIntegral A B := ratFunc_rationalPlace_extension_isIntegral V hV W hord
  let : IsScalarTower A B Ω :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsScalarTower.algebraMap_apply A (RatFunc k) Ω a).trans
        ((IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc κ) Ω a.val).trans
          (IsScalarTower.algebraMap_apply B (RatFunc κ) Ω
            (ratFuncPlaceExtensionRingHom V W hord a)).symm)
  have hcancel (T : Ideal (normalizationCommAlgCat B Ω)) :
      (T.comap e.symm.toRingHom).comap e.toRingHom = T := by
    ext x
    change e.symm (e x) ∈ T ↔ x ∈ T
    rw [e.symm_apply_apply]
  have h :=
    normalizationIntegralBaseNativeRingEquiv_comap_smul A B Ω (RatFunc k) (RatFunc κ)
      (Q.comap e.symm.toRingHom) σ
  change ((σ.restrictScalars (RatFunc k)) • Q.comap e.symm.toRingHom).comap e.toRingHom =
    σ • (Q.comap e.symm.toRingHom).comap e.toRingHom at h
  apply Ideal.comap_injective_of_surjective e.toRingHom e.surjective
  rw [hcancel]
  exact (h.trans (congrArg (σ • ·) (hcancel Q))).symm

/-- Before taking the cover subgroup intersection, the translated native
arithmetic decomposition has the retained image prescribed by that same lift. -/
theorem ratFunc_rationalPlace_contractedDecomposition_map_translate
    (Q : Ideal (normalizationCommAlgCat W.toValuationSubring Ω)) (σ : Gal(Ω/RatFunc κ))
    {P : Type*} [Group P] (j : Gal(Ω/RatFunc k) →* P) :
    let e : normalizationCommAlgCat W.toValuationSubring Ω ≃+*
        normalizationCommAlgCat V.toValuationSubring Ω :=
      ratFuncRationalPlaceNormalizationEquiv V hV W hord (Ω := Ω)
    let Qa := Q.comap e.symm.toRingHom
    let Qa' := (σ • Q).comap e.symm.toRingHom
    (MulAction.stabilizer Gal(Ω/RatFunc k) Qa').map j =
      ((MulAction.stabilizer Gal(Ω/RatFunc k) Qa).map j).map
        (MulAut.conj (j (σ.restrictScalars (RatFunc k)))).toMonoidHom := by
  intro e Qa Qa'
  have h : Qa' = σ.restrictScalars (RatFunc k) • Qa :=
    ratFunc_rationalPlace_contraction_smul V hV W hord Q σ
  rw [h, MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun f => (MulAction.stabilizer Gal(Ω/RatFunc k) Qa).map f)
  apply MonoidHom.ext
  intro x
  change j (σ.restrictScalars (RatFunc k) * x * (σ.restrictScalars (RatFunc k))⁻¹) =
    j (σ.restrictScalars (RatFunc k)) * j x * (j (σ.restrictScalars (RatFunc k)))⁻¹
  rw [map_mul, map_mul, map_inv]

end Contraction

/-- The retained image of each original translated decomposition is
compared by the given marked isomorphism at the same pair of prime lifts. -/
theorem markedCyclicDecomposition_match_of_translated_images
    {A B : Type*} [Group A] [Group B] (Φ : A ≃* B)
    (I₁ : Subgroup A) (I₂ : Subgroup B) (d : B)
    (hI : (I₁.map Φ.toMonoidHom).map (MulAut.conj d).toMonoidHom = I₂)
    (s₁ : A) (s₂ : B) (hs : s₂ = Φ s₁ * d⁻¹)
    (D₁ : Subgroup A) (D₂ : Subgroup B)
    (hD₁ : D₁ = (Subgroup.normalizer (I₁ : Set A)).map (MulAut.conj s₁).toMonoidHom)
    (hD₂ : D₂ = (Subgroup.normalizer (I₂ : Set B)).map (MulAut.conj s₂).toMonoidHom) :
    D₁.map Φ.toMonoidHom = D₂ := by
  have hD : ((Subgroup.normalizer (I₁ : Set A)).map Φ.toMonoidHom).map
      (MulAut.conj d).toMonoidHom = Subgroup.normalizer (I₂ : Set B) := by
    rw [Subgroup.map_equiv_normalizer_eq, Subgroup.map_equiv_normalizer_eq, hI]
  rw [hD₁, hD₂]
  exact markedPeripheral_map_translate_of_related_representatives Φ
    (Subgroup.normalizer (I₁ : Set A)) (Subgroup.normalizer (I₂ : Set B)) d s₁ s₂ hs hD

/-- The two original cover intersections and their chart images use the
same ambient subgroups whose retained translates are matched. -/
theorem exists_matchedCyclicRawDecomposition_at_lift
    {P Q V W X Y A B : Type*}
    [Group P] [Group Q] [Group V] [Group W] [Group X] [Group Y] [Group A] [Group B]
    (m₁ : P →* A) (m₂ : Q →* B) (Φ : A ≃* B)
    (i₁ : V →* P) (i₂ : W →* Q) (f : V →* X) (g : W →* Y)
    (D₁ : Subgroup P) (D₂ : Subgroup Q) (C₁ : Subgroup X) (C₂ : Subgroup Y)
    (I₁ : Subgroup A) (I₂ : Subgroup B) (d : B) (s₁ : A) (s₂ : B)
    (hI : (I₁.map Φ.toMonoidHom).map (MulAut.conj d).toMonoidHom = I₂) (hs : s₂ = Φ s₁ * d⁻¹)
    (hD₁ : D₁.map m₁ = (Subgroup.normalizer (I₁ : Set A)).map (MulAut.conj s₁).toMonoidHom)
    (hD₂ : D₂.map m₂ = (Subgroup.normalizer (I₂ : Set B)).map (MulAut.conj s₂).toMonoidHom)
    (hlocal₁ : ∃ (U : Subgroup V) (c : X),
      U.map i₁ = D₁ ⊓ i₁.range ∧ U.map f = C₁.map (MulAut.conj c).toMonoidHom)
    (hlocal₂ : ∃ (U : Subgroup W) (c : Y),
      U.map i₂ = D₂ ⊓ i₂.range ∧ U.map g = C₂.map (MulAut.conj c).toMonoidHom) :
    ∃ (U₁ : Subgroup V) (U₂ : Subgroup W) (c₁ : X) (c₂ : Y),
      (D₁.map m₁).map Φ.toMonoidHom = D₂.map m₂ ∧
      U₁.map i₁ = D₁ ⊓ i₁.range ∧ U₂.map i₂ = D₂ ⊓ i₂.range ∧
      U₁.map f = C₁.map (MulAut.conj c₁).toMonoidHom ∧
      U₂.map g = C₂.map (MulAut.conj c₂).toMonoidHom := by
  obtain ⟨U₁, c₁, hi₁, hc₁⟩ := hlocal₁
  obtain ⟨U₂, c₂, hi₂, hc₂⟩ := hlocal₂
  have hD := markedCyclicDecomposition_match_of_translated_images Φ I₁ I₂ d hI s₁ s₂ hs
    (D₁.map m₁) (D₂.map m₂) hD₁ hD₂
  exact ⟨U₁, U₂, c₁, c₂, hD, hi₁, hi₂, hc₁, hc₂⟩

end AnabelianGeometry.WeightFiltration
