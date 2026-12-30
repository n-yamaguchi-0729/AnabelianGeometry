/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Inertia

/-! # Unit radicals and the pro-2 part of inertia -/

public section

namespace Nyll.NeukirchUchida.Rigid

open IsLocalRing IntermediateField Horizontal Nyll.NeukirchUchida.Cyclotomic
open RamificationTheory.HilbertRamification.ValuationSubring

variable {L B : Type*} [Field L] [Field B] [Algebra L B] {u : B} {n : ℕ}

private theorem period_radical (g : Gal(B/L)) (hu : u ≠ 0)
    (he : g (u ^ (2 ^ n)) = u ^ (2 ^ n)) :
    (g ^ (2 ^ (n + n))) u = u := by
  let h := g ^ (2 ^ n)
  have hf : Fixes g 2 := by
    simpa only [show 2 - 1 = (1 : ℕ) by rfl, pow_one] using fixes_pred_pow g Nat.prime_two
  have hh : h (u ^ (2 ^ n)) = u ^ (2 ^ n) :=
    (MulAction.stabilizer Gal(B/L) (u ^ (2 ^ n))).pow_mem (x := g) he (2 ^ n)
  have hr : (h u / u) ^ (2 ^ n) = 1 := by
    rw [div_pow, ← map_pow, hh, div_self (pow_ne_zero _ hu)]
  rw [pow_add, pow_mul]
  change (h ^ (2 ^ n)) u = u
  rw [pow_apply_of_fixed_ratio (show h u = h u / u * u from (div_mul_cancel₀ _ hu).symm)
    (hf.pow_prime_power two_ne_zero _ _ hr), hr, one_mul]

variable [CharZero B] {V : ValuationSubring B} [CharZero (ResidueField V)]

/-- An inertia element that fixes a nonzero power of a unit fixes the unit. -/
theorem inertia_fixes_of_pow [NeZero n] {t : V.decompositionSubgroup L}
    (ht : t ∈ V.inertiaSubgroup L) (hu : V.valuation u = 1) (hp : t.val (u ^ n) = u ^ n) :
    t.val u = u := by
  let H := MulAction.stabilizer Gal(B/L) (u ^ n)
  let E := fixedField H
  have hx : u ^ n ∈ E := (mem_fixedField_iff H _).mpr fun _ hg ↦ hg
  have hf : t.val ∈ E.fixingSubgroup :=
    (mem_fixingSubgroup_iff E _).mpr fun _ hy ↦ (mem_fixedField_iff H _).mp hy _ hp
  let s : V.decompositionSubgroup E := ⟨E.fixingSubgroupEquiv ⟨t.val, hf⟩, t.property⟩
  have hs : s ∈ V.inertiaSubgroup E := by
    rw [← Horizontal.residueAction_ker, MonoidHom.mem_ker, AlgEquiv.ext_iff] at ht ⊢
    exact ht
  exact inertia_fixes_unit_radical E V (n := n) hu
    (fun g ↦ by rw [← map_pow]; exact g.commutes (⟨_, hx⟩ : E)) s hs

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A] [IsGalois L B]
    {U : ValuationSubring A} {φ : Gal(A/K) ≃ₜ* Gal(B/L)}

/-- Transport on pro-2 inertia alone forces the full inertia group to fix
every unit radical whose 2-power is fixed. -/
theorem fixes_unit_radical
    (h : ∀ t ∈ U.inertiaSubgroup K, IsPElement 2 t.val →
      ∃ s ∈ V.inertiaSubgroup L, s.val = φ t.val)
    {g : U.decompositionSubgroup K} (hg : g ∈ U.inertiaSubgroup K)
    (hu : V.valuation u = 1) (he : φ g.val (u ^ (2 ^ n)) = u ^ (2 ^ n)) : φ g.val u = u := by
  let H := (inertiaGroupInAut K U).map φ.toMulEquiv.toMonoidHom
  let J : OpenSubgroup Gal(B/L) :=
    ⟨MulAction.stabilizer Gal(B/L) (u ^ (2 ^ n)), stabilizer_isOpen_of_isIntegral _⟩
  have hc : IsClosed (H : Set Gal(B/L)) :=
    φ.toHomeomorph.isClosedMap _ (inertiaGroupInAut_isClosed K U)
  have hmem : φ g.val ∈ H ⊓ J.toSubgroup := ⟨⟨g.val, ⟨g, hg, rfl⟩, rfl⟩, he⟩
  have hu₀ := V.valuation.ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  by_contra hm
  obtain ⟨_, ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, hh⟩, hp, hm'⟩ := exists_primary_moving Nat.prime_two
    (hc.inter J.isClosed) hmem hm (period_radical _ hu₀ he)
  have hp' : IsPElement 2 t.val := by
    change IsPElement 2 (φ t.val) at hp
    simpa only [φ.symm_apply_apply] using hp.map φ.symm
  obtain ⟨s, hs, hs'⟩ := h t ht hp'
  apply hm'
  change φ t.val u = u
  rw [← hs']
  exact inertia_fixes_of_pow (n := 2 ^ n) hs hu (by rw [hs']; exact hh)

end Nyll.NeukirchUchida.Rigid
