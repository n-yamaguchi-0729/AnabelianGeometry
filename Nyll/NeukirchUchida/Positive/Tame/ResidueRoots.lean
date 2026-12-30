/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Commutator
public import Nyll.NeukirchUchida.Positive.Tame.PowerCriterion

/-! # Reading residue roots of unity from commutators -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {p ℓ a : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime]

private theorem residue_exponent [IsAlgClosed A] [CharP A p] (hne : ℓ ≠ p)
    (g : U.decompositionSubgroup K) (t : U.inertiaSubgroup K)
    (hc : IsPElement p (g.val * t.val.val * g.val⁻¹ * (t.val.val ^ a)⁻¹))
    (E : FiniteGaloisIntermediateField K A) {r : ℕ} (hr : orderOf (levelI E U t) = ℓ ^ r)
    (z : ResidueField U) (hz : z ^ ℓ ^ r = 1) : residueAction K U g z = z ^ a := by
  have : CharP (ResidueField U) p := residue_charP U
  have := Horizontal.isAlgClosed_residueField U
  have := neZero_cast (ResidueField U)
    (((Nat.coprime_primes hp.out hℓ.out).mpr hne.symm).pow_right r)
  obtain ⟨q, -, hq⟩ := KummerAction.cyclotomic_exponent (residueAction K U g) (ℓ ^ r)
  let W := U.comap (algebraMap E A)
  let f := ResidueField.map (U.comapHom (algebraMap E A))
  have : CharP (ResidueField W) p := f.charP f.injective p
  have hf (x : ResidueField W) (hx : x ^ ℓ ^ r = 1) :
      residueAction K W (levelD E U g) x = x ^ q := by
    apply f.injective
    rw [map_pow]
    exact (levelD_reduction E U g x).trans (hq _ (by rw [← map_pow, hx, map_one]))
  let b := MulAut.conjNormal g t * (t ^ a)⁻¹
  obtain ⟨m, hm⟩ := levelI_order E U (t := b) hc
  have he : levelI E U b = MulAut.conjNormal (levelD E U g) (levelI E U t) *
      (levelI E U t ^ a)⁻¹ := by
    apply Subtype.ext
    change levelD E U (g * t.val * g⁻¹ * (t.val ^ a)⁻¹) = levelD E U g * levelD E U t.val *
      (levelD E U g)⁻¹ * (levelD E U t.val ^ a)⁻¹
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow]
  rw [he] at hm
  have ht : levelI E U t ^ ℓ ^ r = 1 := by rw [← hr, pow_orderOf_eq_one]
  have ha := finite_commutator_test hne _ _ ht hm hf
  have hd : q ≡ a [MOD ℓ ^ r] := by
    rw [← hr, ← pow_eq_pow_iff_modEq, ha]
  rw [hq z hz]
  exact (IsOfFinOrder.pow_eq_pow_iff_modEq (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨ℓ ^ r, pow_pos hℓ.out.pos _, hz⟩) |>.mpr
      (hd.of_dvd (orderOf_dvd_of_pow_eq_one hz)))

private theorem large_level [IsGalois K A] (t : U.inertiaSubgroup K)
    (ht : IsPElement ℓ t.val.val) {n : ℕ} (hn : t.val.val ^ (ℓ ^ n) ≠ 1) :
    ∃ (E : FiniteGaloisIntermediateField K A) (r : ℕ), n ≤ r ∧ orderOf (levelI E U t) = ℓ ^ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (show ⇑(t.val.val ^ (ℓ ^ n)) ≠ ⇑(1 : Gal(A/K))
    from fun e ↦ hn (DFunLike.coe_injective e))
  let E := FiniteGaloisIntermediateField.adjoin K {x}
  obtain ⟨m, hm⟩ := levelI_order E U ht
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hℓ.out).mp (orderOf_dvd_of_pow_eq_one hm)
  refine ⟨E, r, ?_, hr⟩
  by_contra! he
  have hh : levelI E U (t ^ ℓ ^ n) = 1 := by
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, hr]
    exact pow_dvd_pow ℓ he.le
  have hh' : levelD E U (t ^ ℓ ^ n).val = 1 := congrArg Subtype.val hh
  have h := levelD_apply E U (t ^ ℓ ^ n).val
    ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton _)⟩
  rw [hh'] at h
  exact hx h.symm

/-- A wild commutator with a nontrivial primary inertia element detects
the action on every layer of the corresponding residue tower. -/
theorem residue_tower_galois [IsGalois K A] [IsAlgClosure K A] [CharP A p]
    (hne : ℓ ≠ p) (g : U.decompositionSubgroup K) (t : U.inertiaSubgroup K)
    (ht : IsPElement ℓ t.val.val) (hn : t.val.val ≠ 1)
    (hf : ∀ n : ℕ, Fixes t.val.val (ℓ ^ n))
    (hc : IsPElement p (g.val * t.val.val * g.val⁻¹ * (t.val.val ^ a)⁻¹))
    (n : ℕ) (z : ResidueField U) (hz : z ^ ℓ ^ n = 1) : residueAction K U g z = z ^ a := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := neZero_cast A ((Nat.coprime_primes hp.out hℓ.out).mpr hne.symm)
  obtain ⟨E, r, hr, ho⟩ := large_level t ht (primary_power_ne_one ht hn hf n)
  exact residue_exponent hne g t hc E ho z (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one hz).trans (pow_dvd_pow ℓ hr)))

/-- The commutator criterion is unchanged after passage to the perfection. -/
theorem residue_tower [IsAlgClosure K A] [CharP A p]
    (hne : ℓ ≠ p) (g : U.decompositionSubgroup K)
    {t : U.decompositionSubgroup K} (hi : t ∈ U.inertiaSubgroup K)
    (ht : IsPElement ℓ t.val) (hn : t.val ≠ 1)
    (hf : ∀ n : ℕ, Fixes t.val (ℓ ^ n))
    (hc : IsPElement p (g.val * t.val * g.val⁻¹ * (t.val ^ a)⁻¹))
    (n : ℕ) (z : ResidueField U) (hz : z ^ ℓ ^ n = 1) : residueAction K U g z = z ^ a := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have := closure_perfection K A
  let e := perfectionGalois K A
  let s : U.decompositionSubgroup (perfectClosure K A) := ⟨e.symm g.val, g.property⟩
  let u : U.inertiaSubgroup (perfectClosure K A) := ⟨_, inertia_perfection t hi⟩
  have hne' : u.val.val ≠ 1 := (map_ne_one_iff e.symm e.symm.injective).mpr hn
  have hc' := hc.map e.symm
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at hc'
  obtain ⟨y, rfl⟩ := residue_surjective z
  have h := residue_tower_galois hne s u (ht.map e.symm) hne' hf hc' n _ hz
  change s • residue U y = residue U y ^ a at h
  change g • residue U y = residue U y ^ a
  rw [← ResidueField.residue_smul] at h ⊢
  exact h

end Nyll.NeukirchUchida.Positive
