/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsPadicAction
public import Nyll.ProCGroups.Completion.PadicPowerRange
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # A common p-adic parameter on the actual primary quotient of full roots

A topological generator of the original full roots inverse limit induces an
isomorphism from the p-adic integers to its actual maximal pro-p quotient.
Surjectivity is the proved closed-power range. Injectivity is detected by every
original finite p-power roots coordinate, which is primitive by topological
generation. Neither an abstract roots model nor a parameter isomorphism is assumed.
-/

@[expose] public section
noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Generation ProCGroups.InverseSystems
open ProCGroups.Completion

namespace EtaleFundamentalGroups.Inertia

universe u
attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

variable (k E : Type u) [Field k] [Field E] [CharZero k] [CharZero E] [IsAlgClosed E]
variable (p : ℕ) [Fact p.Prime]

local instance primaryRootsStageCommGroup (m : InvertibleExponent k) :
    CommGroup ((primeToRootsSystem k E).X m) :=
  inferInstanceAs (CommGroup (rootsOfUnity m.val E))

omit [CharZero k] in
private theorem fullRoots_generator_finite_projection_primitive
    (t : (primeToRootsSystem k E).inverseLimit)
    (ht : TopologicallyGenerates ({t} : Set (primeToRootsSystem k E).inverseLimit))
    (m : InvertibleExponent k) :
    IsPrimitiveRoot ((primeToRootsSystem k E).projection m t) m.val := by
  let : NeZero m.val := ⟨(InvertibleExponent.pos k m).ne'⟩
  let f : (primeToRootsSystem k E).inverseLimit →ₜ* (primeToRootsSystem k E).X m :=
    ⟨projectionHom (primeToRootsSystem k E) m, (primeToRootsSystem k E).continuous_projection m⟩
  have hrange : f.toMonoidHom.range = ⊤ :=
    MonoidHom.range_eq_top.mpr (primeToRoots_projection_surjective k E m)
  have hgen : (Subgroup.zpowers (f t)).topologicalClosure = ⊤ :=
    (topologicalClosure_zpowers_image_eq_range f t ht).trans hrange
  have hclosed : (Subgroup.zpowers (f t)).topologicalClosure ≤ Subgroup.zpowers (f t) :=
    (Subgroup.zpowers (f t)).topologicalClosure_minimal le_rfl (isClosed_discrete _)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  calc
    orderOf (f t) = Nat.card ((primeToRootsSystem k E).X m) :=
      orderOf_eq_card_of_forall_mem_zpowers (fun a => hclosed (hgen.ge (Subgroup.mem_top a)))
    _ = m.val := HasEnoughRootsOfUnity.natCard_rootsOfUnity E m.val

/-- The original topological root generator gives an injective p-adic parameter
on the actual primary quotient. Every p-power coordinate is used in the proof. -/
theorem primaryRoots_padicPower_injective
    (t : (primeToRootsSystem k E).inverseLimit)
    (ht : TopologicallyGenerates ({t} : Set (primeToRootsSystem k E).inverseLimit)) :
    Function.Injective (padicPowerHom p
      (proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p))
      (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
        (primeToRootsSystem k E).inverseLimit) t)) := by
  let R := (primeToRootsSystem k E).inverseLimit
  let N := proCResidualCore (FiniteGroupClass.pGroup p) R
  let q : R →ₜ* R ⧸ N := ContinuousMonoidHom.quotientMk N
  let hQ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) (R ⧸ N) :=
    proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p)
  apply (MonoidHom.ker_eq_bot_iff (padicPowerHom p hQ (q t)).toMonoidHom).mp
  apply le_antisymm ?_ bot_le
  intro a ha
  change a = 1
  apply Multiplicative.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let m : InvertibleExponent k :=
    ⟨p ^ n, isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero))⟩
  let : TopologicalSpace (rootsOfUnity (p ^ n) E) := ⊥
  let : DiscreteTopology (rootsOfUnity (p ^ n) E) := ⟨rfl⟩
  let H := (primeToRootsSystem k E).X m
  let f : R →ₜ* H :=
    ⟨projectionHom (primeToRootsSystem k E) m, (primeToRootsSystem k E).continuous_projection m⟩
  have hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) H :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed
      ⟨inferInstance, IsPGroup.of_card (n := n) (HasEnoughRootsOfUnity.natCard_rootsOfUnity E _)⟩
  let fp := lift_proCResidualCoreQuotient (FiniteGroupClass.pGroup_hereditary p) f hH
  have hft : fp (q t) = f t :=
    lift_proCResidualCoreQuotient_mk (FiniteGroupClass.pGroup_hereditary p) f hH t
  have hkill : fp (q t) ^ p ^ n = 1 := by
    rw [hft]
    exact Subtype.ext (mem_rootsOfUnity _ (f t).val |>.mp (f t).property)
  have hpow : f t ^ (a.toAdd.toZModPow n).val = 1 := by
    have hm := map_padicPowerHom_eq_finite_power p hQ fp (q t) n hkill a.toAdd
    have ha' : padicPowerHom p hQ (q t) a = 1 := ha
    change fp (padicPowerHom p hQ (q t) a) =
      fp (q t) ^ (a.toAdd.toZModPow n).val at hm
    rw [ha', map_one, hft] at hm
    exact hm.symm
  have hprim : IsPrimitiveRoot (f t) (p ^ n) :=
    fullRoots_generator_finite_projection_primitive k E t ht m
  have hval : (a.toAdd.toZModPow n).val = 0 :=
    hprim.pow_inj (ZMod.val_lt _) (pow_pos (Fact.out : p.Prime).pos n)
      (hpow.trans (pow_zero (f t)).symm)
  change a.toAdd.toZModPow n = (PadicInt.toZModPow n) 0
  rw [map_zero]
  exact (ZMod.val_eq_zero _).mp hval

omit [CharZero k] [CharZero E] [IsAlgClosed E] in
/-- The same original full-roots generator parametrizes its entire actual primary quotient. -/
theorem primaryRoots_padicPower_surjective
    (t : (primeToRootsSystem k E).inverseLimit)
    (ht : TopologicallyGenerates ({t} : Set (primeToRootsSystem k E).inverseLimit)) :
    Function.Surjective (padicPowerHom p
      (proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p))
      (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
        (primeToRootsSystem k E).inverseLimit) t)) := by
  let R := (primeToRootsSystem k E).inverseLimit
  let N := proCResidualCore (FiniteGroupClass.pGroup p) R
  let q : R →ₜ* R ⧸ N := ContinuousMonoidHom.quotientMk N
  apply MonoidHom.range_eq_top.mp
  rw [padicPowerHom_range_eq_closure_zpowers]
  change (Subgroup.zpowers (q t)).topologicalClosure = ⊤
  rw [topologicalClosure_zpowers_image_eq_range q t ht]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)

/-- The actual primary quotient of the full roots system has a common p-adic
parameter, derived from an original topological root generator. -/
theorem exists_primaryRoots_padic_equiv :
    Nonempty (Multiplicative ℤ_[p] ≃ₜ*
      ((primeToRootsSystem k E).inverseLimit ⧸ proCResidualCore (FiniteGroupClass.pGroup p)
        (primeToRootsSystem k E).inverseLimit)) := by
  obtain ⟨t, ht⟩ := primeToRoots_exists_topological_generator k E
  let f := padicPowerHom p
    (proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation p))
    (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
      (primeToRootsSystem k E).inverseLimit) t)
  exact ⟨ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous
    ⟨primaryRoots_padicPower_injective k E p t ht,
      primaryRoots_padicPower_surjective k E p t ht⟩⟩

end EtaleFundamentalGroups.Inertia
