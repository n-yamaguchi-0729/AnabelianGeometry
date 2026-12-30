/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ClosedCuspOriginalInertiaImage
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.SchemeTheory.LocalGeometry.ConstantPullbackStalkEvaluation

/-! # Realizing each original cusp normalization prime on the geometric curve -/

@[expose] public section

noncomputable section

open SchemeTheory EtaleFundamentalGroups.Inertia
open scoped TensorProduct

namespace AnabelianGeometry.CuspidalInertia

universe u

variable (k A κ Ω : Type u)
  [Field k] [CommRing A] [IsLocalRing A] [Field κ] [Field Ω]
  [Algebra k A] [Algebra k κ] [Algebra k Ω] [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower k A Ω] [IsScalarTower k κ Ω]
  [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  [Algebra (A ⊗[k] κ) Ω] [IsScalarTower A (A ⊗[k] κ) Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  [Algebra.IsAlgebraic k (A ⧸ Q.under A)]

omit [IsLocalRing A] in
/-- The two coefficients of the actual normalization residue determine the contraction
to the tensor of the original local ring with the prescribed constants. -/
private theorem closedCusp_tensorPrime_liesOver_of_residue
    (s : (A ⊗[k] κ) →+* κ)
    (hA : ∀ a : A, s (algebraMap A (A ⊗[k] κ) a) = closedCuspResidueMap k A κ Ω Q a)
    (hκ : ∀ b : κ, s ((1 : A) ⊗ₜ[k] b) = b)
    (hκΩ : ∀ b : κ, algebraMap (A ⊗[k] κ) Ω ((1 : A) ⊗ₜ[k] b) = algebraMap κ Ω b) :
    (Q.comap (normalizationIntegralBaseRingEquiv A (A ⊗[k] κ) Ω).toRingHom).LiesOver
      (RingHom.ker s) := by
  let B := A ⊗[k] κ
  let T := normalizationCommAlgCat A Ω
  let e := normalizationIntegralBaseRingEquiv A B Ω
  let j : B →+* T := e.toRingHom.comp (algebraMap B (integralClosure B Ω))
  let r := Ideal.Quotient.mk Q
  let q := arithmeticConstantResidueMap k A κ Ω Q
  have hj (b : B) : algebraMap (integralClosure A Ω) Ω (j b) = algebraMap B Ω b :=
    (normalizationIntegralBaseRingEquiv_toAmbient A B Ω
      (algebraMap B (integralClosure B Ω) b)).trans
      (IsScalarTower.algebraMap_apply B (integralClosure B Ω) Ω b).symm
  have hq : q.comp s = r.comp j := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply RingHom.ext
      intro a
      change q (s (algebraMap A B a)) = r (j (algebraMap A B a))
      rw [hA, closedCuspResidueMap_coefficient]
      apply congrArg r
      apply Subtype.ext
      exact (IsScalarTower.algebraMap_apply A B Ω a).trans (hj _).symm
    · apply RingHom.ext
      intro b
      change q (s ((1 : A) ⊗ₜ[k] b)) = r (j ((1 : A) ⊗ₜ[k] b))
      rw [hκ]
      change r (arithmeticConstantNormalizationMap k A κ Ω b) = _
      apply congrArg r
      apply Subtype.ext
      exact (hκΩ b).symm.trans (hj _).symm
  constructor
  ext b
  change s b = 0 ↔ j b ∈ Q
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change s b = 0 ↔ (r.comp j) b = 0
  rw [← hq]
  change s b = 0 ↔ q (s b) = 0
  exact (map_eq_zero_iff q (closedCusp_constantResidueMap_bijective k A κ Ω Q).injective).symm

end AnabelianGeometry.CuspidalInertia

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open AlgebraicCurve NeronModelInfra SchemeTheory EtaleFundamentalGroups.Inertia
open AnabelianGeometry.CuspidalInertia
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

universe u

attribute [local instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd

local instance placeAmbientAlgebra {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] (v : Place k F) : Algebra v.toValuationSubring Ω :=
  Algebra.ofSubsemiring v.toValuationSubring

local instance placeAmbientTower {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] (v : Place k F) : IsScalarTower v.toValuationSubring F Ω :=
  IsScalarTower.of_algebraMap_eq' rfl

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  [IsAlgClosure k κ]
  {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

local notation "b" => Spec.algebraMap k κ
local notation "Z" => pullback c b
local notation "a" => pullback.fst c b
local notation "d" => pullback.snd c b
local notation "F" => C.functionField
local notation "L" => Scheme.functionField (pullback c (Spec.algebraMap k κ))

variable [IsIntegral (pullback c (Spec.algebraMap k κ))]
  (Ω : Type u) [Field Ω] [Algebra C.functionField Ω]
  [Algebra (Scheme.functionField (pullback c (Spec.algebraMap k κ))) Ω]
  [Algebra κ Ω] [Algebra k Ω]
  [Algebra C.functionField (Scheme.functionField (pullback c (Spec.algebraMap k κ)))]
  [Algebra k C.functionField]
  [IsScalarTower C.functionField (Scheme.functionField (pullback c (Spec.algebraMap k κ))) Ω]
  [IsScalarTower k κ Ω] [IsScalarTower k C.functionField Ω]
  [IsGalois (Scheme.functionField (pullback c (Spec.algebraMap k κ))) Ω]

include k in
/-- Every normalization prime above the original closed point comes from
an actual place of the geometric compactification and a prime over that place. -/
theorem exists_geometric_place_prime_contracting_original
    (hk : algebraMap k F = baseToFunctionField c)
    (hκ : ∀ t : κ, algebraMap L Ω (baseToFunctionField d t) = algebraMap κ Ω t)
    (y : C) (hy : IsClosed ({y} : Set C)) :
    let : Algebra κ L := (baseToFunctionField d).toAlgebra
    let M : CurveModel κ L := CurveModel.ofSmoothProperCurve (k := κ) (C := Z) d
    let A := C.presheaf.stalk y
    let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
    ∀ (_ : algebraMap F L = M.constantBaseEmbedding c (Iso.refl Z))
      (Q : Ideal (normalizationCommAlgCat A Ω)) (_ : Q.IsMaximal),
      ∃ (s : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase),
        a (s.val (IsLocalRing.closedPoint κ)) = y ∧
        ∃ (q : Ideal (normalizationCommAlgCat (M.pointEquivPlace s).toValuationSubring Ω))
          (_ : q.IsMaximal), NormalizationPrimeContractsAlongAmbient Q q := by
  intro algL M A aAΩ hF Q hQ
  have : Q.IsMaximal := hQ
  let : Algebra k A := stalkAlgebra c y
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap k F t = _
    rw [hk]
    exact baseToFunctionField_apply_eq_algebraMap_stalk c y t
  have : IsScalarTower k A Ω := IsScalarTower.to₁₂₄ k A F Ω
  have hunder : Q.under A = IsLocalRing.maximalIdeal A :=
    normalizationResidueBaseIdeal_eq_maximalIdeal A Ω Q
  have : Algebra.IsAlgebraic k (A ⧸ Q.under A) := by
    rw [hunder]
    exact Scheme.stalkResidue_isAlgebraic_of_closed c y hy
  let r₀ : A →ₐ[k] κ :=
    { closedCuspResidueMap k A κ Ω Q with
      commutes' := closedCuspResidueMap_base k A κ Ω Q }
  have hr₀ : IsLocalHom r₀.toRingHom := by
    constructor
    intro t ht
    by_contra hNotUnit
    have hker : RingHom.ker r₀.toRingHom = IsLocalRing.maximalIdeal A :=
      closedCuspResidueMap_ker k A κ Ω Q
    exact (isUnit_iff_ne_zero.mp ht) (RingHom.mem_ker.mp (hker.symm ▸ hNotUnit))
  obtain ⟨s, hs₀, hs, hsA⟩ :=
    Scheme.exists_constantPullback_point_of_stalkEvaluation c y r₀ hr₀
  subst y
  let S : SchemeHomOver (𝟙 (Spec (.of κ))) M.toBase :=
    ⟨s, hs.trans (Category.id_comp _).symm⟩
  let z := (pointEquivClosedPoint M.toBase S)
  let V := M.stalkValuationEquiv z
  let R := (M.pointEquivPlace S).toValuationSubring
  let B := A ⊗[k] κ
  obtain ⟨P, hP, w, r, hr, hA, hconst, hwA, hwκ⟩ :=
    Scheme.exists_constantPullback_stalkTensorPrime_eval c s hs
  change Ideal B at P
  have : P.IsPrime := hP
  let ψ : R ≃+* Localization.AtPrime P := V.symm.trans w
  let aBR : Algebra B R := (ψ.symm.toRingHom.comp (algebraMap B _)).toAlgebra
  let : Algebra B R := aBR
  let ψ' : Localization.AtPrime P ≃ₐ[B] R := AlgEquiv.ofCommutes ψ.symm (fun _ => rfl)
  have : IsLocalization.AtPrime R P := IsLocalization.isLocalization_of_algEquiv P.primeCompl ψ'
  let : Algebra B L := ((algebraMap R L).comp (algebraMap B R)).toAlgebra
  have : IsScalarTower B R L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsDomain B := constantTensor_stalk_isDomain (κ := κ) c _
  have : IsFractionRing B L := isFractionRing_of_localized_constantTensor (R := R) P
  let : Algebra B Ω := ((algebraMap L Ω).comp (algebraMap B L)).toAlgebra
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B R Ω := IsScalarTower.to₁₂₄ B R L Ω
  have hleft (t : A) : algebraMap B R (algebraMap A B t) = V (((a).stalkMap z.val).hom t) := by
    apply ψ.injective
    change ψ (ψ.symm (algebraMap B (Localization.AtPrime P) (algebraMap A B t))) = _
    rw [ψ.apply_symm_apply]
    exact (congrArg (fun f => w f) (V.symm_apply_apply _)).trans (hwA t) |>.symm
  have hright (t : κ) :
      algebraMap B R ((1 : A) ⊗ₜ[k] t) = V (stalkAlgebraMap d z.val t) := by
    apply ψ.injective
    change ψ (ψ.symm (algebraMap B (Localization.AtPrime P) ((1 : A) ⊗ₜ[k] t))) = _
    rw [ψ.apply_symm_apply]
    exact (congrArg (fun f => w f) (V.symm_apply_apply _)).trans (hwκ t) |>.symm
  have hleftL (t : A) : algebraMap B L (algebraMap A B t) =
      algebraMap F L (algebraMap A F t) := by
    have h := M.constantBaseEmbedding_stalk c (Iso.refl Z) z.val t
    have hv := M.stalkValuationEquiv_coe z (((a).stalkMap z.val).hom t)
    change algebraMap R L (algebraMap B R (algebraMap A B t)) = _
    rw [hleft]
    exact hv.trans (h.symm.trans (DFunLike.congr_fun hF _).symm)
  have : IsScalarTower A B Ω := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap F Ω (algebraMap A F t) =
      algebraMap L Ω (algebraMap B L (algebraMap A B t))
    rw [hleftL, IsScalarTower.algebraMap_apply F L Ω]
  have hrightΩ (t : κ) : algebraMap B Ω ((1 : A) ⊗ₜ[k] t) = algebraMap κ Ω t := by
    change algebraMap L Ω (algebraMap R L (algebraMap B R ((1 : A) ⊗ₜ[k] t))) = _
    rw [hright]
    have hv := M.stalkValuationEquiv_coe z (stalkAlgebraMap d z.val t)
    have hf := (baseToFunctionField_apply_eq_algebraMap_stalk d z.val t).symm
    exact (congrArg (algebraMap L Ω) (hv.trans
      ((congrArg M.ffEquiv.symm hf).trans (show M.ffEquiv.symm _ = _ from rfl)))).trans (hκ t)
  have hres (t : A) : r (algebraMap A B t) = closedCuspResidueMap k A κ Ω Q t := by
    rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl] at hsA
    have hh := hsA.trans (Category.id_comp (CommRingCat.ofHom r₀.toRingHom))
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) t
    exact (hA t).trans h
  have hover := closedCusp_tensorPrime_liesOver_of_residue k A κ Ω Q r hres hconst hrightΩ
  rw [hr] at hover
  let e := normalizationIntegralBaseRingEquiv A B Ω
  let q := (Q.comap e.toRingHom).map (normalizationBaseLocalizationRingMap B R Ω)
  obtain ⟨hq, hqQ⟩ := normalizationIntegralLocalizedBase_prime_data A B R Ω L P Q hover
  have hContract := normalizationPrimeContractsAlongAmbient_comap
    (normalizationIntegralLocalizedBaseRingMap A B R Ω)
    (normalizationIntegralLocalizedBaseRingMap_toAmbient A B R Ω) q
  exact ⟨S, rfl, q, hq, hqQ ▸ hContract⟩

end AnabelianGeometry.WeightFiltration
