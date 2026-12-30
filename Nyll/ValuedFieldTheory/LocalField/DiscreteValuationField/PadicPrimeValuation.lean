/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicField
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.SmoothPadicLift

/-! # The prime-residue valuation of an injective p-adic lift -/

public section

noncomputable section

open IsLocalRing
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

local notation "Γ" => WithZero (Multiplicative ℤ)

private theorem padicComap_apply_p {K : Type*} [Field K] (β : K →+* ℚ_[p]) :
    ((padicDVRValuation p).comap β) (p : K) = WithZero.exp (-1 : ℤ) := by
  rw [Valuation.comap_apply, map_natCast]
  exact padicDVRValuation_apply_p p

/-- Any embedding into the p-adic field pulls back its p-adic valuation to
a discrete valuation, with the same rational prime as a uniformizer. -/
theorem padicComap_isRankOneDiscrete {K : Type*} [Field K] (β : K →+* ℚ_[p]) :
    ((padicDVRValuation p).comap β).IsRankOneDiscrete := by
  let v := (padicDVRValuation p).comap β
  let u := Units.mk0 (WithZero.exp (-1 : ℤ) : Γ) WithZero.exp_ne_zero
  have hu : ((u : Γ)) = v (p : K) := (padicComap_apply_p p β).symm
  have hpow (z : Γ) (hz : z ≠ 0) : (u : Γ) ^ (-WithZero.log z) = z := by
    apply (WithZero.exp_log (zpow_ne_zero _ u.ne_zero)).symm.trans
    rw [WithZero.log_zpow, Units.val_mk0, WithZero.log_exp, smul_eq_mul, mul_neg_one, neg_neg,
      WithZero.exp_log hz]
  have hsurj : Function.Surjective v := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, (map_zero v).trans hz.symm⟩
    · refine ⟨(p : K) ^ (-WithZero.log z), ?_⟩
      rw [map_zpow₀, ← hu]
      exact hpow z hz
  refine ⟨⟨u, ?_, ?_⟩⟩
  · ext a
    constructor
    · rintro _
      obtain ⟨x, hx⟩ := hsurj (a : Γ)
      exact (MonoidWithZeroHom.mem_valueGroup_iff_of_comm (v : K →*₀ Γ)).mpr
        ⟨1, by change v 1 ≠ 0; rw [map_one]; exact one_ne_zero, x, by
          change v 1 * (a : Γ) = v x
          rw [map_one, one_mul, hx]⟩
    · rintro _
      refine Subgroup.mem_zpowers_iff.mpr ⟨-WithZero.log (a : Γ), ?_⟩
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      exact hpow a a.ne_zero
  · change WithZero.exp (-1 : ℤ) < WithZero.exp (0 : ℤ)
    exact WithZero.exp_lt_exp.mpr (by decide)

/-- The prime-field point of a smooth integral model is induced by a discrete
valuation on its own fraction field. The residue field remains the chosen
prime field, including when the fraction field has positive transcendence degree. -/
theorem exists_primeResidueValuation_of_smooth
    {A K : Type*} [CommRing A] [IsDomain A] [Algebra.Smooth ℤ A]
    [Field K] [Algebra A K] [IsFractionRing A K] (s : A →+* ZMod p) :
    ∃ (v : Valuation K Γ), v.IsRankOneDiscrete ∧
      ∃ (i : A →+* v.valuationSubring) (e : ResidueField v.valuationSubring ≃+* ZMod p),
        v.valuationSubring.subtype.comp i = algebraMap A K ∧
        e.toRingHom.comp ((residue v.valuationSubring).comp i) = s := by
  obtain ⟨f, hf, hs⟩ := exists_injective_padicLift_of_smooth p s
  let γ : A →+* ℚ_[p] := PadicInt.Coe.ringHom.comp f
  have hi : Function.Injective γ := fun a b h => hf (Subtype.ext h)
  let β : K →+* ℚ_[p] := IsFractionRing.lift hi
  have hβ (a : A) : β (algebraMap A K a) = (f a : ℚ_[p]) :=
    IsFractionRing.lift_algebraMap hi a
  let w := padicDVRValuation p
  let v := w.comap β
  have hv : v.IsRankOneDiscrete := padicComap_isRankOneDiscrete p β
  let E := padicIntEquivValuationSubring p
  have hval (a : A) : v (algebraMap A K a) ≤ 1 := by
    change w (β (algebraMap A K a)) ≤ 1
    rw [hβ a, ← padicIntEquivValuationSubring_coe p (f a)]
    exact (E (f a)).property
  let i := (algebraMap A K).codRestrict v.valuationSubring.toSubring hval
  let I : v.valuationSubring →+* w.valuationSubring :=
    (β.comp v.valuationSubring.subtype).codRestrict w.valuationSubring.toSubring
      (fun x => x.property)
  let j : v.valuationSubring →+* ℤ_[p] := E.symm.toRingHom.comp I
  have hji (a : A) : j (i a) = f a := by
    apply E.injective
    change E (E.symm (I (i a))) = E (f a)
    rw [E.apply_symm_apply]
    apply Subtype.ext
    exact (hβ a).trans (padicIntEquivValuationSubring_coe p (f a)).symm
  let r := (toZMod (p := p)).comp j
  have hker : RingHom.ker r = maximalIdeal v.valuationSubring := by
    ext a
    change toZMod (j a) = 0 ↔ a ∈ maximalIdeal v.valuationSubring
    rw [← RingHom.mem_ker, ker_toZMod, Valuation.mem_maximalIdeal_iff]
    have hmap : E (j a) ∈ maximalIdeal w.valuationSubring ↔
        j a ∈ maximalIdeal ℤ_[p] := by
      rw [mem_maximalIdeal, mem_maximalIdeal]
      exact not_congr (MulEquiv.isUnit_map E)
    rw [← hmap, Valuation.mem_maximalIdeal_iff]
    change w ((E (E.symm (I a)) : w.valuationSubring) : ℚ_[p]) < 1 ↔ v (a : K) < 1
    rw [E.apply_symm_apply]
    rfl
  have hr : Function.Surjective r := by
    intro a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨(n : v.valuationSubring), map_intCast r n⟩
  let e : ResidueField v.valuationSubring ≃+* ZMod p :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hr)
  refine ⟨v, hv, i, e, rfl, ?_⟩
  apply RingHom.ext
  intro a
  change toZMod (j (i a)) = s a
  rw [hji]
  exact RingHom.congr_fun hs a

end PadicInt
