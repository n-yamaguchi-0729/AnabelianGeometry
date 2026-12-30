/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
The lemmas on norm order zero are local additions and compilation by Naganori Yamaguchi
(assisted by OpenAI Codex), consolidated from OrdNormEqZeroFiber and OrdNormEqZeroFiberSeparable.
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.NormTrace.RelNormEqPowIsMaximal
public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import StacksFrontier.RingTheory.OrderOfVanishing.Norm
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Order of a norm at a place

The valuation order agrees with the order of vanishing in Stacks Tag 02MJ.
The terms in the norm formula correspond via the fibres of the place restriction map.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain

namespace AlgebraicCurve.Place

private theorem ordInt_eq_ord_of_equiv {K F R : Type*} [Field K] [Field F] [Algebra K F]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R F] [IsFractionRing R F]
    (w : Place K F) (e : R ≃+* w.toValuationSubring)
    (he : ∀ r, (e r : F) = algebraMap R F r) {x : F} (hx : x ≠ 0) :
    ordInt R x hx = w.ord x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  have hxu : x = algebraMap R F (u : R) * (algebraMap R F π) ^ n := by
    simpa only [Units.smul_def, Algebra.smul_def] using hu
  have horder : ordInt R x hx = n := by
    simp only [ordInt, WithZero.toAdd_unzero_eq_log]
    rw [hxu]
    simp only [map_mul, map_zpow₀, Ring.ordFrac_of_isUnit u.isUnit,
      Ring.ordFrac_irreducible hπ, one_mul, WithZero.log_zpow, WithZero.log_exp, smul_eq_mul,
      mul_one]
  rw [horder, hxu, ← he, ← he]
  exact (w.ord_unit_smul_zpow (Units.map e.toMonoidHom u)
    ((MulEquiv.irreducible_iff e).mpr hπ) n).symm

section ValuationSubring

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

/-- The order of an actual valuation-subring element whose principal ideal
is a maximal-ideal power. -/
theorem ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal
    {r : v.toValuationSubring} {n : ℕ}
    (h : Ideal.span {r} = IsLocalRing.maximalIdeal v.toValuationSubring ^ n) :
    v.ord (r : F) = n := by
  let R := v.toValuationSubring
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hspan : Ideal.span {r} = Ideal.span {π ^ n} :=
    h.trans (by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow])
  have hr : r ≠ 0 := fun hz => pow_ne_zero n hπ.ne_zero
    (Ideal.span_singleton_eq_bot.mp (hspan.symm.trans (Ideal.span_singleton_eq_bot.mpr hz)))
  have hrF := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr
  have hπF := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hπ.ne_zero
  have hlen : ((Module.length R (R ⧸ Ideal.span {π})).toNat : ℤ) = 1 :=
    (ordInt_algebraMap R π hπ.ne_zero hπF).symm.trans
      ((ordInt_eq_ord_of_equiv v (RingEquiv.refl R) (fun _ => rfl) hπF).trans
        (v.ord_coe_irreducible hπ))
  calc
    v.ord (r : F) = ordInt R (algebraMap R F r) hrF :=
      (ordInt_eq_ord_of_equiv v (RingEquiv.refl R) (fun _ => rfl) hrF).symm
    _ = ((Module.length R (R ⧸ Ideal.span {π ^ n})).toNat : ℤ) := by
      rw [ordInt_algebraMap R r hr, hspan]
    _ = n := by
      rw [spanLen_pow R π hπ.ne_zero n, ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_mul, hlen,
        mul_one]


end ValuationSubring

section Extension

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

omit [Algebra.IsSeparable F F'] in
private theorem ordInt_atPrime_eq_ord (v : Place K F)
    (P : HeightOneSpectrum (integralClosureAt F' v))
    [IsDiscreteValuationRing (Localization.AtPrime P.asIdeal)]
    [Algebra (Localization.AtPrime P.asIdeal) F']
    [IsScalarTower (integralClosureAt F' v) (Localization.AtPrime P.asIdeal) F']
    [IsFractionRing (Localization.AtPrime P.asIdeal) F'] {f : F'} (hf : f ≠ 0) :
    ordInt (Localization.AtPrime P.asIdeal) f hf = (placeOfPrime P).ord f := by
  let B := integralClosureAt F' v
  let R := Localization.AtPrime P.asIdeal
  let W := (placeOfPrime P).toValuationSubring
  let : Algebra B W := placeOfPrimeAlgebra v P
  let : IsScalarTower B W F' := placeOfPrimeIsScalarTower v P
  let : IsLocalization.AtPrime W P.asIdeal := placeOfPrimeIsLocalization v P
  let e : R ≃ₐ[B] W := IsLocalization.algEquiv P.asIdeal.primeCompl R W
  have h : (algebraMap W F').comp e.toRingEquiv.toRingHom = algebraMap R F' := by
    apply IsLocalization.ringHom_ext P.asIdeal.primeCompl
    apply RingHom.ext
    intro b
    change algebraMap W F' (e (algebraMap B R b)) = algebraMap R F' (algebraMap B R b)
    rw [e.commutes, ← IsScalarTower.algebraMap_apply B W F',
      ← IsScalarTower.algebraMap_apply B R F']
  refine ordInt_eq_ord_of_equiv (R := R) (placeOfPrime P) e.toRingEquiv (fun r => ?_) hf
  change algebraMap W F' (e r) = algebraMap R F' r
  exact RingHom.congr_fun h r

/-- The order of a norm is the sum of the orders in the fibre weighted by their inertia degrees. -/
theorem ord_norm_eq_sum_fiberOver_of_isSeparable (v : Place K F) {f : F'} (hf : f ≠ 0) :
    v.ord (Algebra.norm F f) = ∑ w ∈ v.fiberOver F', (w.inertiaDeg F : ℤ) * w.ord f := by
  classical
  let A := v.toValuationSubring
  let : Algebra A F' := valuationSubringAlgebra F' v
  have : IsScalarTower A F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := integralClosureAt F' v
  have : IsScalarTower A B F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hB : ¬ IsField B := v.not_isField_integralClosureAt
  let maximal := HeightOneSpectrum.equivMaximalSpectrum hB
  let e : (v.fiberOver F' : Type _) ≃ MaximalSpectrum B :=
    (Equiv.subtypeEquivRight (fun _ => mem_fiberOver v)).trans ((v.fiberEquiv F').trans maximal)
  let : Fintype (MaximalSpectrum B) := Fintype.ofEquiv _ e
  let primeAlgebra (P : MaximalSpectrum B) : Algebra (Localization.AtPrime P.asIdeal) F' :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ P.asIdeal.primeCompl
      (nonZeroDivisors B) P.asIdeal.primeCompl_le_nonZeroDivisors
  let : ∀ P : MaximalSpectrum B, Algebra (Localization.AtPrime P.asIdeal) F' := primeAlgebra
  let primeTower (P : MaximalSpectrum B) :
      IsScalarTower B (Localization.AtPrime P.asIdeal) F' :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ P.asIdeal.primeCompl
      (nonZeroDivisors B) P.asIdeal.primeCompl_le_nonZeroDivisors
  let : ∀ P : MaximalSpectrum B, IsScalarTower B (Localization.AtPrime P.asIdeal) F' := primeTower
  let primeFraction (P : MaximalSpectrum B) : IsFractionRing (Localization.AtPrime P.asIdeal) F' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.asIdeal.primeCompl
      (Localization.AtPrime P.asIdeal) F'
  let : ∀ P : MaximalSpectrum B, IsFractionRing (Localization.AtPrime P.asIdeal) F' := primeFraction
  let primeDvr (P : MaximalSpectrum B) : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B
      (Ring.ne_bot_of_isMaximal_of_not_isField P.isMaximal hB) (Localization.AtPrime P.asIdeal)
  have : ∀ P : MaximalSpectrum B, Ring.KrullDimLE 1 (Localization.AtPrime P.asIdeal) := fun P =>
    let : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) := primeDvr P
    Ring.krullDimLE_iff.mpr
      (IsDiscreteValuationRing.ringKrullDim_eq_one (Localization.AtPrime P.asIdeal)).le
  have hnorm : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr hf
  calc
    v.ord (Algebra.norm F f) = ordInt A (Algebra.norm F f) hnorm :=
      (ordInt_eq_ord_of_equiv v (RingEquiv.refl A) (fun _ => rfl) hnorm).symm
    _ = ∑ P : MaximalSpectrum B, (P.asIdeal.inertiaDeg A : ℤ) *
        ordInt (Localization.AtPrime P.asIdeal) f hf :=
      ord_norm_eq_sum_inertiaDeg_mul_ord A B F F' (algebraMap_integralClosureAt_injective v)
        f hf _ rfl hnorm
    _ = ∑ w ∈ v.fiberOver F', (w.inertiaDeg F : ℤ) * w.ord f := by
      rw [← Finset.sum_attach (v.fiberOver F') (fun w => (w.inertiaDeg F : ℤ) * w.ord f),
        ← Finset.univ_eq_attach]
      refine (Fintype.sum_equiv e _ _ fun w => ?_).symm
      have hw := (mem_fiberOver v).mp w.property
      let P := fiberCenter F' v hw
      let : Algebra (Localization.AtPrime P.asIdeal) F' := primeAlgebra (e w)
      let : IsScalarTower B (Localization.AtPrime P.asIdeal) F' := primeTower (e w)
      let : IsFractionRing (Localization.AtPrime P.asIdeal) F' := primeFraction (e w)
      let : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) := primeDvr (e w)
      change (w.val.inertiaDeg F : ℤ) * w.val.ord f =
        (P.asIdeal.inertiaDeg A : ℤ) * ordInt (Localization.AtPrime P.asIdeal) f hf
      have hplace : placeOfPrime P = w.val :=
        congrArg Subtype.val ((v.fiberEquiv F').symm_apply_apply ⟨w.val, hw⟩)
      rw [inertiaDeg_eq_inertiaDeg_fiberCenter v hw, ordInt_atPrime_eq_ord v P hf, hplace]

/-- The norm has order zero at the base place when the element has order zero across the fibre. -/
theorem ord_norm_eq_zero_of_forall_fiber_of_isSeparable [HasPrincipalDivisors K F'] {f : F'}
    (hf : f ≠ 0) (v : Place K F) (h : ∀ w ∈ v.fiber F', w.ord f = 0) :
    v.ord (Algebra.norm F f) = 0 := by
  rw [v.ord_norm_eq_sum_fiberOver_of_isSeparable hf, ← Place.fiber_eq_fiberOver]
  exact Finset.sum_eq_zero fun w hw => by rw [h w hw, mul_zero]

variable {v : Place K F} {w : Place K F'}

/-- The relative norm of the actual height-one centre of an extending place. -/
theorem relNorm_fiberCenter (hw : w.restrict F = v) :
    Ideal.relNorm v.toValuationSubring (fiberCenter F' v hw).asIdeal
      = IsLocalRing.maximalIdeal v.toValuationSubring ^ w.inertiaDeg F := by
  let P := fiberCenter F' v hw
  let p := IsLocalRing.maximalIdeal v.toValuationSubring
  have : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  have : P.asIdeal.LiesOver p := fiberCenter_liesOver hw
  exact (AlgebraicCurve.relNorm_eq_pow_of_isMaximal_of_isSeparable F F' P.asIdeal p).trans
    (congrArg (p ^ ·) (inertiaDeg_eq_inertiaDeg_fiberCenter v hw).symm)


/-- The norm of the actual principal ideal, over all places above the base place. -/
theorem relNorm_span_singleton_of_isSeparable {c : integralClosureAt F' v} (hc : c ≠ 0) :
    Ideal.relNorm v.toValuationSubring (Ideal.span {c}) =
      IsLocalRing.maximalIdeal v.toValuationSubring ^
        (∑ w ∈ v.fiberOver F',
          w.inertiaDeg F * (w.ord (algebraMap (integralClosureAt F' v) F' c)).toNat) := by
  let A := v.toValuationSubring
  let B := integralClosureAt F' v
  let r := Algebra.intNorm A B c
  have hcoe : (r : F) = Algebra.norm F (algebraMap B F' c) :=
    Algebra.algebraMap_intNorm (A := A) (B := B) (K := F) (L := F') c
  have hcF : algebraMap B F' c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B F')).mpr hc
  have hr : r ≠ 0 := fun hz => (Algebra.norm_ne_zero_iff (R := F)).mpr hcF
    (hcoe.symm.trans (show (r : F) = 0 by rw [hz]; rfl))
  have hspan : Ideal.span {r} ≠ ⊥ := fun h => hr (Ideal.span_singleton_eq_bot.mp h)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hspan hπ
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at hn
  have horder := v.ord_norm_eq_sum_fiberOver_of_isSeparable hcF
  rw [← hcoe, v.ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal hn] at horder
  have hn_sum : (n : ℤ) = (∑ w ∈ v.fiberOver F',
      w.inertiaDeg F * (w.ord (algebraMap B F' c)).toNat : ℕ) := by
    rw [horder, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Nat.cast_mul, Int.toNat_of_nonneg
      (w.ord_nonneg_of_mem (forall_mem_of_restrict_eq ((mem_fiberOver v).mp hw) c))]
  rw [Ideal.relNorm_singleton]
  change Ideal.span {r} = _
  rw [hn, Int.ofNat_injective hn_sum]

end Extension

end AlgebraicCurve.Place
