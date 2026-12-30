/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.ProCGroups.Completion.PadicPowers
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsProcyclic
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsResidueAction
public import Nyll.GaloisCohomology.Kummer.Concrete.PrimitiveRootCoordinates

/-!
# The actual cyclotomic action in every pro-p image of full tame roots

The complete prime-to-characteristic roots limit is retained. A continuous map from that
limit to a pro-p group carries its literal coefficient action to the actual p-adic
cyclotomic power. Finite-stage factorization and primitive roots prove this without
replacing the original roots system by a single-prime system.
-/

@[expose] public section
noncomputable section

open ProCGroups ProCGroups.InverseSystems ProCGroups.ProC ProCGroups.Completion

namespace EtaleFundamentalGroups.Inertia

private theorem rootsOfUnity_hom_coefficient_eq_pow
    {E H : Type*} [Field E] [CharZero E] [IsAlgClosed E] [Group H]
    (p : ℕ) [Fact p.Prime] (n d : ℕ) (hd : 0 < d)
    (f : rootsOfUnity (d * p ^ n) E →* H)
    (hkill : ∀ y : H, y ^ p ^ n = 1) (σ : E ≃+* E)
    (t : rootsOfUnity (d * p ^ n) E) :
    f (restrictRootsOfUnity σ.toMonoidHom (d * p ^ n) t) =
      f t ^ ((cyclotomicCharacter E p σ : ℤ_[p]).toZModPow n).val := by
  have hpos : 0 < d * p ^ n := Nat.mul_pos hd (pow_pos (Fact.out : p.Prime).pos n)
  let : NeZero (d * p ^ n) := ⟨hpos.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (d * p ^ n)
  let ζ : Eˣ := (hz.isUnit hpos.ne').unit
  have hζ : IsPrimitiveRoot ζ (d * p ^ n) := hz.isUnit_unit hpos.ne'
  let ξ : rootsOfUnity (d * p ^ n) E := ⟨ζ, hζ.mem_rootsOfUnity⟩
  obtain ⟨e, _he, hσ⟩ := hζ.eq_pow_of_mem_rootsOfUnity
    ((restrictRootsOfUnity σ.toMonoidHom (d * p ^ n) ξ).property)
  have hσξ : restrictRootsOfUnity σ.toMonoidHom (d * p ^ n) ξ = ξ ^ e :=
    Subtype.ext hσ.symm
  let a : ZMod (p ^ n) := (cyclotomicCharacter E p σ : ℤ_[p]).toZModPow n
  have hprim : IsPrimitiveRoot (ζ ^ d) (p ^ n) := hζ.pow hpos rfl
  have hσpower : Units.map σ.toMonoidHom (ζ ^ d) = (ζ ^ d) ^ a.val := by
    apply Units.ext
    exact cyclotomicCharacter.spec p σ ((ζ ^ d : Eˣ) : E)
      (congrArg (fun u : Eˣ => (u : E)) hprim.pow_eq_one)
  have heq : (ζ ^ d) ^ e = (ζ ^ d) ^ a.val := by
    calc
      (ζ ^ d) ^ e = (ζ ^ e) ^ d := pow_right_comm ζ d e
      _ = Units.map σ.toMonoidHom (ζ ^ d) := by
        rw [map_pow]
        exact congrArg (fun u : Eˣ => u ^ d) hσ
      _ = (ζ ^ d) ^ a.val := hσpower
  have hmod : e ≡ a.val [MOD p ^ n] := by
    have h := pow_eq_pow_iff_modEq.mp heq
    rwa [IsPrimitiveRoot.iff_orderOf.mp hprim] at h
  have hpower : f ξ ^ e = f ξ ^ a.val :=
    pow_eq_pow_of_modEq hmod (hkill (f ξ))
  obtain ⟨b, _hb, hb⟩ := hζ.eq_pow_of_mem_rootsOfUnity t.property
  have ht : ξ ^ b = t := Subtype.ext hb
  rw [← ht, map_pow, hσξ, map_pow, map_pow, hpower, pow_right_comm, map_pow]

/-- Every finite continuous image of the full roots limit has the actual
cyclotomic scalar, computed at any exponent killing its target. -/
theorem primeToRoots_finite_coefficient_eq_pow
    (k E : Type*) [Field k] [Field E] [CharZero k] [CharZero E] [IsAlgClosed E]
    (p : ℕ) [Fact p.Prime]
    {H : Type*} [Group H] [TopologicalSpace H] [Finite H] [DiscreteTopology H]
    (f : (primeToRootsSystem k E).inverseLimit →ₜ* H)
    (n : ℕ) (hkill : ∀ y : H, y ^ p ^ n = 1)
    (σ : E ≃+* E) (t : (primeToRootsSystem k E).inverseLimit) :
    f (primeToRootsCoefficientMap k E σ.toRingHom t) =
      f t ^ ((cyclotomicCharacter E p σ : ℤ_[p]).toZModPow n).val := by
  obtain ⟨m, β, _hβ, hβfac⟩ :=
    (primeToRootsSystem k E).factors_through_projection_finite_group_hom
      (InvertibleExponent.directed k) f.toMonoidHom f.continuous
  let M : InvertibleExponent k := ⟨m.val * p ^ n, isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr
      (Nat.mul_pos (InvertibleExponent.pos k m)
        (pow_pos (Fact.out : p.Prime).pos n)).ne')⟩
  have hmM : m ≤ M := dvd_mul_right m.val (p ^ n)
  let βM : rootsOfUnity (m.val * p ^ n) E →* H :=
    β.comp (rootsOfUnityPowerTransition E hmM)
  have hfac (x : (primeToRootsSystem k E).inverseLimit) :
      βM ((primeToRootsSystem k E).projection M x) = f x := by
    change β (rootsOfUnityPowerTransition E hmM (x.val M)) = f x
    rw [show rootsOfUnityPowerTransition E hmM (x.val M) = x.val m from
      x.property m M hmM]
    exact (congrFun hβfac x).symm
  calc
    f (primeToRootsCoefficientMap k E σ.toRingHom t) =
        βM ((primeToRootsSystem k E).projection M
          (primeToRootsCoefficientMap k E σ.toRingHom t)) := (hfac _).symm
    _ = βM ((primeToRootsSystem k E).projection M t) ^
        ((cyclotomicCharacter E p σ : ℤ_[p]).toZModPow n).val :=
      rootsOfUnity_hom_coefficient_eq_pow p n m.val (InvertibleExponent.pos k m)
        βM hkill σ ((primeToRootsSystem k E).projection M t)
    _ = f t ^ ((cyclotomicCharacter E p σ : ℤ_[p]).toZModPow n).val :=
      congrArg (fun y : H => y ^
        ((cyclotomicCharacter E p σ : ℤ_[p]).toZModPow n).val) (hfac t)

/-- A discrete image of a continuous p-adic power is the ordinary power
of the same original image by the finite residue of its exponent. -/
theorem map_padicPowerHom_eq_finite_power
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (p : ℕ) [Fact p.Prime]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (f : G →ₜ* H) (g : G) (n : ℕ) (hg : f g ^ p ^ n = 1) (a : ℤ_[p]) :
    f (padicPowerHom p hG g (Multiplicative.ofAdd a)) =
      f g ^ (a.toZModPow n).val := by
  have hmaps : (fun x : ℤ_[p] => f (padicPowerHom p hG g (Multiplicative.ofAdd x))) =
      (fun x : ℤ_[p] => finitePadicPower p (f g) n hg (Multiplicative.ofAdd x)) := by
    apply (PadicInt.denseRange_intCast (p := p)).equalizer
      (f.continuous.comp ((padicPowerHom p hG g).continuous.comp continuous_ofAdd))
      ((finitePadicPower p (f g) n hg).continuous.comp continuous_ofAdd)
    funext m
    change f (padicPowerHom p hG g (Multiplicative.ofAdd (m : ℤ_[p]))) =
      finitePadicPower p (f g) n hg (Multiplicative.ofAdd (m : ℤ_[p]))
    rw [padicPowerHom_int, map_zpow, finitePadicPower_int]
  calc
    f (padicPowerHom p hG g (Multiplicative.ofAdd a)) =
        finitePadicPower p (f g) n hg (Multiplicative.ofAdd a) := congrFun hmaps a
    _ = f g ^ (a.toZModPow n).val := by
      change finiteCyclicPower p (f g) n hg (Multiplicative.ofAdd (a.toZModPow n)) = _
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] using
        finiteCyclicPower_int p (f g) n hg ((a.toZModPow n).val : ℤ)

/-- Any actual pro-p image of the full roots limit carries the original
coefficient action by the p-adic cyclotomic character. No p-primary replacement
of the roots limit or compatibility hypothesis is supplied. -/
theorem primeToRoots_coefficient_eq_padicPower
    (k E : Type*) [Field k] [Field E] [CharZero k] [CharZero E] [IsAlgClosed E]
    (p : ℕ) [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) G)
    (f : (primeToRootsSystem k E).inverseLimit →ₜ* G)
    (σ : E ≃+* E) (t : (primeToRootsSystem k E).inverseLimit) :
    f (primeToRootsCoefficientMap k E σ.toRingHom t) =
      padicPowerHom p hG (f t)
        (Multiplicative.ofAdd (cyclotomicCharacter E p σ : ℤ_[p])) := by
  apply hG.eq_of_forall_openNormalSubgroupInClass_quotient_eq
  intro U
  let q := U.quotientProj
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp U.property.2
  have hkill (y : G ⧸ (U.val : Subgroup G)) : y ^ p ^ n = 1 := by
    rw [← hn]
    exact pow_card_eq_one'
  change q (f (primeToRootsCoefficientMap k E σ.toRingHom t)) =
    q (padicPowerHom p hG (f t)
      (Multiplicative.ofAdd (cyclotomicCharacter E p σ : ℤ_[p])))
  rw [map_padicPowerHom_eq_finite_power p hG q (f t) n (hkill (q (f t)))]
  exact primeToRoots_finite_coefficient_eq_pow k E p (q.comp f) n hkill σ t

end EtaleFundamentalGroups.Inertia
