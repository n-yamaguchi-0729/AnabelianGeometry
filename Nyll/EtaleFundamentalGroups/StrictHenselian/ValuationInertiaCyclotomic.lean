/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkValuationInertia
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.FinitePrimePowerRoots
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Nontrivial cyclotomic action of the original valuation inertia -/

public section

open ValuationTheory.DiscreteValuationField

namespace EtaleFundamentalGroups.StrictHenselian

/-- The actual valuation inertia moves every primitive root of sufficiently
large characteristic-primary order. -/
theorem exists_primePower_level_moved_by_valuation_inertia
    (R E K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    [Field K] [IsAlgClosed K] [CharZero K] [Algebra E K] [Algebra.IsAlgebraic E K]
    (V : ValuationSubring K) [Algebra R V] [Algebra R K] [IsScalarTower R V K]
    [IsScalarTower R E K] [IsLocalHom (algebraMap R V)]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p] :
    ∃ n : ℕ, ∀ ζ : K, IsPrimitiveRoot ζ (p ^ (n + 1)) →
      ∃ d : V.inertiaSubgroup E, ((d : V.decompositionSubgroup E) : Gal(K/E)) ζ ≠ ζ := by
  obtain ⟨S, hDom, hDVR, _, _, r, i, hr, _, hri, hi, hI⟩ :=
    exists_strictStalk_inertia_realization R E K V
  let : IsDomain S := hDom
  let : IsDiscreteValuationRing S := hDVR
  let : IsLocalHom r := hr
  let g := (algebraMap V K).comp i
  have hg : Function.Injective g := (IsFractionRing.injective V K).comp hi
  let : CharZero S := RingHom.charZero g
  let : CharP (IsLocalRing.ResidueField S) p :=
    charP_of_injective_ringHom (IsLocalRing.ResidueField.map r).injective p
  let F := FractionRing S
  let j : F →+* K := IsFractionRing.lift (K := F) hg
  let : Algebra F K := j.toAlgebra
  have hre : Function.Injective (g.comp r) := by
    have h : g.comp r = (algebraMap E K).comp (algebraMap R E) := by
      rw [RingHom.comp_assoc, hri, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
    rw [h]
    exact (algebraMap E K).injective.comp (IsFractionRing.injective R E)
  have hrj : Function.Injective ((algebraMap S F).comp r) := by
    intro a b hab
    apply hre
    change g (r a) = g (r b)
    have h := congrArg j hab
    change j (algebraMap S F (r a)) = j (algebraMap S F (r b)) at h
    simpa only [j, IsFractionRing.lift_algebraMap] using h
  let k : E →+* F := IsFractionRing.lift hrj
  let : Algebra E F := k.toAlgebra
  have hTower : j.comp k = algebraMap E K := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro a
    change j (k (algebraMap R E a)) = _
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
    change algebraMap V K (i (r a)) = algebraMap E K (algebraMap R E a)
    rw [show i (r a) = algebraMap R V a from DFunLike.congr_fun hri a,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  let : IsScalarTower E F K := IsScalarTower.of_algebraMap_eq' hTower.symm
  let : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.extendScalars (algebraMap E F).injective
  let : IsAlgClosure F K := ⟨inferInstance, inferInstance⟩
  let n := (IsDiscreteValuationRing.addVal S (p : S)).toNat
  refine ⟨n, fun ζ hζ ↦ ?_⟩
  by_contra! hfix
  have hfixed (σ : Gal(K/F)) : σ ζ = ζ := by
    have hσ (a : S) : (σ.restrictScalars E) (algebraMap V K (i a)) =
        algebraMap V K (i a) := by
      change σ (g a) = g a
      rw [← IsFractionRing.lift_algebraMap (K := F) hg a]
      exact σ.commutes (algebraMap S F a)
    obtain ⟨d, hd⟩ := hI (σ.restrictScalars E) hσ
    change (σ.restrictScalars E) ζ = ζ
    rw [← hd]
    exact hfix d
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed ζ).mpr hfixed
  have hxpow : x ^ (p ^ (n + 1)) = 1 := (algebraMap F K).injective (by
    rw [map_pow, hx, hζ.pow_eq_one, map_one])
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (pow_pos hp.pos (n + 1)) (hxpow.symm ▸ isIntegral_one (R := S))
  have hypow : y ^ (p ^ (n + 1)) = 1 := (IsFractionRing.injective S F) (by
    rw [map_pow, hy, hxpow, map_one])
  have hζpow : ζ ^ (p ^ n) = 1 := by
    have he := congrArg ((algebraMap F K).comp (algebraMap S F))
      (primePower_pow_eq_one_of_exists p ⟨n + 1, hypow⟩)
    rwa [map_pow, RingHom.comp_apply, hy, hx, map_one] at he
  exact (Nat.not_succ_le_self n) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    ((hζ.pow_eq_one_iff_dvd _).mp hζpow))

end EtaleFundamentalGroups.StrictHenselian
