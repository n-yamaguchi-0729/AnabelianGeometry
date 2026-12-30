/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Mathlib.RingTheory.DedekindDomain.Dvr
import Nyll.SchemeTheory.RingTheory.Localization.InertiaDegree

/-! # Ramification and residue degrees at the center of a valuation ring -/

@[expose] public section

namespace ValuationSubring.DVR

open IsDedekindDomain IsLocalRing

variable {C F : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
  [Field F] [Algebra C F]
  [IsDedekindDomain (integralClosure C F)] [IsFractionRing (integralClosure C F) F]

/-- The local product of ramification index and residue degree comes from the prime on the
normalization. -/
theorem ramificationIdx_mul_inertiaDeg_atPrime (K : Type*) [Field K] [Algebra C K]
    [IsFractionRing C K] [Algebra K F] [IsScalarTower C K F]
    (v : HeightOneSpectrum (integralClosure C F)) :
    let W := v.valuationSubringAtPrime F
    let := overAlgebra W (over_valuationSubringAtPrime v).mem
    (maximalIdeal W).ramificationIdx C * (maximalIdeal W).inertiaDeg C =
      v.asIdeal.ramificationIdx C * v.asIdeal.inertiaDeg C := by
  intro W _
  have : IsScalarTower C (integralClosure C F) W :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (integralClosure C F)
      v.ne_bot W
  exact IsLocalization.AtPrime.ramificationIdx_mul_inertiaDeg_maximalIdeal C v.asIdeal
    (IsDiscreteValuationRing.not_a_field W)

/-- The ramification index times the residue degree can be calculated on the prime center. -/
theorem ramificationIdx_mul_inertiaDeg_eq_center (K : Type*) [Field K] [Algebra C K]
    [IsFractionRing C K] [Algebra K F] [IsScalarTower C K F]
    (B : ValuationSubring F) (h : Over C B) :
    let := overAlgebra B h.mem
    (maximalIdeal B).ramificationIdx C * (maximalIdeal B).inertiaDeg C =
      (center B h.mem).ramificationIdx C * (center B h.mem).inertiaDeg C := by
  intro _
  let v := primeAtCenter K B h
  have he : (⟨B, h⟩ : {V : ValuationSubring F // Over C V}) =
      ⟨v.valuationSubringAtPrime F, over_valuationSubringAtPrime v⟩ :=
    Subtype.ext (valuationSubringAtCenter_eq K B h).symm
  let localProduct (V : {V : ValuationSubring F // Over C V}) : ℕ :=
    let := overAlgebra V.val V.property.mem
    (maximalIdeal V.val).ramificationIdx C * (maximalIdeal V.val).inertiaDeg C
  exact (congrArg localProduct he).trans (ramificationIdx_mul_inertiaDeg_atPrime K v)

end ValuationSubring.DVR
