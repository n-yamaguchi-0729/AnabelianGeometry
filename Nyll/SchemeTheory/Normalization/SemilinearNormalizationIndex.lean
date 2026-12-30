/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.NumberTheory.RamificationInertia.Ramification
import StacksFrontier.RingTheory.DiscreteValuationRing.EppUniverseDescent

/-!
# Normalization and ramification under a compatible pair of ring equivalences

This lemma transports both the local base ring and the extension field. It identifies
a scheme boundary-stalk normalization with the original place normalization without imposing
a matching-prime hypothesis.
-/

@[expose] public section

noncomputable section

namespace SchemeTheory

variable {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  [Algebra R S] [Algebra R' S']

/-- A compatible pair of ring equivalences preserves every bound on
the exponent of the target ideal containing the extended source ideal. -/
theorem sSup_pow_map_equiv (eR : R ≃+* R') (eS : S ≃+* S')
    (h : (algebraMap R' S').comp eR.toRingHom = eS.toRingHom.comp (algebraMap R S))
    (p : Ideal R) (q : Ideal S) :
    sSup {n : ℕ | p.map (algebraMap R S) ≤ q ^ n} =
      sSup {n : ℕ | (p.map eR.toRingHom).map (algebraMap R' S') ≤
        (q.map eS.toRingHom) ^ n} := by
  apply congrArg sSup
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [Ideal.map_map, h, ← Ideal.map_map, ← Ideal.map_pow]
  exact (Ideal.relIsoOfBijective eS.toRingHom eS.bijective).symm.le_iff_le.symm

/-- Tame indices on all original maximal ideals remain tame after a compatible
change of base and ambient rings. No prime matching data is required. -/
theorem coprime_normalization_ramification_of_compatible
    (eR : R ≃+* R') (eS : S ≃+* S')
    (h : (algebraMap R' S').comp eR.toRingHom = eS.toRingHom.comp (algebraMap R S))
    [IsLocalRing R] [IsLocalRing R'] (p : ℕ)
    (htame : ∀ (q : Ideal (integralClosure R S)) [q.IsMaximal],
      p.Coprime (sSup {n : ℕ |
        (IsLocalRing.maximalIdeal R).map (algebraMap R (integralClosure R S)) ≤ q ^ n}))
    (q' : Ideal (integralClosure R' S')) [q'.IsMaximal] :
    p.Coprime (sSup {n : ℕ |
      (IsLocalRing.maximalIdeal R').map (algebraMap R' (integralClosure R' S')) ≤ q' ^ n}) := by
  let e := Stacks.EppTheorem.integralClosureRingEquivOfSquare eR eS
    (fun a => (DFunLike.congr_fun h a).symm)
  let q : Ideal (integralClosure R S) := q'.map e.symm
  have : q.IsMaximal := Ideal.map_isMaximal_of_equiv e.symm
  have hcompat : ∀ a : R, algebraMap R' (integralClosure R' S') (eR a) =
      e (algebraMap R (integralClosure R S) a) :=
    fun a => Subtype.ext (DFunLike.congr_fun h a)
  have hmax : (IsLocalRing.maximalIdeal R).map eR = IsLocalRing.maximalIdeal R' :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv eR)
  have hq : q.map e = q' := by
    change (q'.map e.symm.toRingHom).map e.toRingHom = q'
    rw [Ideal.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, Ideal.map_id]
  have hidx := sSup_pow_map_equiv eR e (RingHom.ext hcompat)
    (IsLocalRing.maximalIdeal R) q
  erw [hmax, hq] at hidx
  rw [← hidx]
  exact htame q

end SchemeTheory
