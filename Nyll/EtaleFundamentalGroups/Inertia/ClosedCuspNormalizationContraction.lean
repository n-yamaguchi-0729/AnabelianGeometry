/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationLocalizedBaseDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueDVR

/-! # Contraction of a chosen geometric normalization prime at a closed cusp -/

public section

noncomputable section

open SchemeTheory

namespace EtaleFundamentalGroups.Inertia

universe u

/-- The fixed geometric normalization prime can be used to choose the
original maximal prime by contraction. Localizing it recovers the same
geometric prime and preserves the required lying-over relation. -/
theorem normalizationIntegralLocalizedBase_prime_contract_data
    (A B R L Ω : Type u)
    [CommRing A] [CommRing B] [CommRing R] [IsLocalRing R] [Field L] [Field Ω]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra B R]
    [Algebra A Ω] [Algebra B Ω] [Algebra R Ω]
    [IsScalarTower A B Ω] [IsScalarTower B R Ω]
    [Algebra B L] [IsFractionRing B L] [Algebra L Ω] [IsScalarTower B L Ω]
    (P : Ideal B) [P.IsMaximal] [IsLocalization.AtPrime R P]
    (q : Ideal (normalizationCommAlgCat R Ω)) [q.IsMaximal] :
    let Q := q.comap (normalizationIntegralLocalizedBaseRingMap A B R Ω)
    let QB := Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom
    Q.IsMaximal ∧ QB.LiesOver P ∧ QB.map (normalizationBaseLocalizationRingMap B R Ω) = q := by
  intro Q QB
  let S := integralClosure B Ω
  let T := integralClosure R Ω
  let φ : S →+* T := normalizationBaseLocalizationRingMap B R Ω
  let e := normalizationIntegralBaseRingEquiv A B Ω
  have hQB : QB = q.comap φ := by
    ext b
    change φ (e.symm (e b)) ∈ q ↔ φ b ∈ q
    rw [e.symm_apply_apply]
  have hcoef : φ.comp (algebraMap B S) = (algebraMap R T).comp (algebraMap B R) :=
    RingHom.ext (fun b => Subtype.ext (IsScalarTower.algebraMap_apply B R Ω b))
  have hqR : q.under R = IsLocalRing.maximalIdeal R :=
    normalizationResidueBaseIdeal_eq_maximalIdeal R Ω q
  have hBase : QB.under B = P := by
    calc
      QB.under B = (q.under R).under B := by
        rw [hQB]
        ext b
        change φ (algebraMap B S b) ∈ q ↔ algebraMap R T (algebraMap B R b) ∈ q
        exact Iff.of_eq (congrArg (fun c : T => c ∈ q) (DFunLike.congr_fun hcoef b))
      _ = P := by rw [hqR, IsLocalization.AtPrime.under_maximalIdeal R P]
  have : (show Ideal T from q).IsPrime := (inferInstance : q.IsMaximal).isPrime
  have hprime : (Ideal.comap φ (show Ideal T from q)).IsPrime := Ideal.IsPrime.comap φ
  have : QB.IsPrime := hQB.symm ▸ hprime
  have : QB.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := B) QB
      (hBase.symm ▸ (inferInstance : P.IsMaximal))
  have hQ : QB.comap e.symm.toRingHom = Q := by
    ext b
    change φ (e.symm (e (e.symm b))) ∈ q ↔ φ (e.symm b) ∈ q
    rw [e.apply_symm_apply]
  have hQmax : Q.IsMaximal :=
    hQ ▸ Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective
  refine ⟨hQmax, ⟨hBase.symm⟩, ?_⟩
  let : Algebra S T := φ.toAlgebra
  have : IsScalarTower B S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B R T := IsScalarTower.of_algebraMap_eq fun b =>
    Subtype.ext (IsScalarTower.algebraMap_apply B R Ω b)
  have : IsLocalization (Algebra.algebraMapSubmonoid Ω P.primeCompl) Ω :=
    IsLocalization.of_le_isUnit fun y hy => by
      obtain ⟨b, hb, rfl⟩ := hy
      change IsUnit (algebraMap B Ω b)
      rw [isUnit_iff_ne_zero, IsScalarTower.algebraMap_apply B L Ω,
        map_ne_zero_iff _ (algebraMap L Ω).injective,
        map_ne_zero_iff _ (IsFractionRing.injective B L)]
      exact fun h => hb (h ▸ P.zero_mem)
  let M := Algebra.algebraMapSubmonoid S P.primeCompl
  have : IsLocalization M T :=
    IsLocalization.integralClosure (R := B) (S := Ω) (Rf := R) (Sf := Ω) P.primeCompl
  rw [hQB]
  exact IsLocalization.map_under M T q

end EtaleFundamentalGroups.Inertia
