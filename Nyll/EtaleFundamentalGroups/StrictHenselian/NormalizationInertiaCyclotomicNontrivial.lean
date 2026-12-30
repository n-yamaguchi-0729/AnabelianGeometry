/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeStalkFixedField
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkDVR
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.FinitePrimePowerRoots

/-! # Nontrivial characteristic-primary cyclotomic action of actual inertia -/

public section

open AlgebraicGeometry EtaleFundamentalGroups.Inertia
open ValuationTheory.DiscreteValuationField

namespace EtaleFundamentalGroups.StrictHenselian

attribute [local instance] normalizationInertiaImageAction

/-- In mixed characteristic the original normalization inertia moves every
primitive root at a sufficiently large p-power level. The bound is the
ramification valuation of p in the original strict étale stalk. -/
theorem exists_primePower_level_moved_by_normalization_inertia
    (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [CharZero L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]
    (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p] :
    ∃ n : ℕ, ∀ ζ : L, IsPrimitiveRoot ζ (p ^ (n + 1)) →
      ∃ σ ∈ Q.inertia Gal(L/K), σ ζ ≠ ζ := by
  let : Algebra.IsAlgebraic A L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K) (C := L)).mpr inferInstance
  let : FaithfulSMul A L :=
    (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
      (Module.IsTorsionFree.trans_faithfulSMul A K L)
  let : HenselianLocalRing (Localization.AtPrime Q) :=
    (integralClosure_primeLocalization_strictHenselian_of_algebraic A L Q).1
  let : IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime Q)) :=
    (integralClosure_primeLocalization_strictHenselian_of_algebraic A L Q).2
  let b := integralClosurePrimeBaseMap A L Q
  let : IsLocalHom b :=
    integralClosurePrimeBaseMap_isLocalHom A L Q (integralClosure_maximalPrime_under A L Q)
  let φ := (IsLocalRing.residue (Localization.AtPrime Q)).comp b
  let : IsLocalHom φ := RingHom.isLocalHom_comp _ _
  let S := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : IsDiscreteValuationRing S := geometricStalk_isDiscreteValuationRing φ
  let f : FractionRing S →+* L := geometricStalkFractionToNormalizationField A L Q
  have hf : Function.Injective f := geometricStalkFractionToNormalizationField_injective A L Q
  have : CharZero S := RingHom.charZero (f.comp (algebraMap S (FractionRing S)))
  let r : A →+* S := geometricStalkStructureMap φ
  let : IsLocalHom r := geometricStalkStructureMap_isLocalHom φ
  let r₀ := IsLocalRing.ResidueField.map r
  let : CharP (IsLocalRing.ResidueField S) p := charP_of_injective_ringHom r₀.injective p
  let n := (IsDiscreteValuationRing.addVal S (p : S)).toNat
  refine ⟨n, fun ζ hζ => ?_⟩
  by_contra! hfix
  obtain ⟨x, hx⟩ := (geometricStalkFractionToNormalizationField_mem_range_iff A K L Q ζ).mpr hfix
  have hxpow : x ^ (p ^ (n + 1)) = 1 := hf (by rw [map_pow, hx, hζ.pow_eq_one, map_one])
  have hi : IsIntegral S (x ^ (p ^ (n + 1))) := hxpow.symm ▸ isIntegral_one
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (pow_pos hp.pos (n + 1)) hi
  have hypow : y ^ (p ^ (n + 1)) = 1 := IsFractionRing.injective S (FractionRing S) (by
    rw [map_pow, hy, hxpow, map_one])
  have hbound : y ^ (p ^ n) = 1 := primePower_pow_eq_one_of_exists p ⟨n + 1, hypow⟩
  have hζpow : ζ ^ (p ^ n) = 1 := by
    have he := congrArg (f.comp (algebraMap S (FractionRing S))) hbound
    rwa [map_pow, RingHom.comp_apply, hy, hx, map_one] at he
  obtain ⟨m, hm, heq⟩ := (Nat.dvd_prime_pow hp).mp (hζ.pow_eq_one_iff_dvd _ |>.mp hζpow)
  have hn : m = n.succ := Nat.pow_right_injective hp.two_le heq.symm
  rw [hn] at hm
  exact Nat.not_succ_le_self n hm

end EtaleFundamentalGroups.StrictHenselian
