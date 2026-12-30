/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.KummerTheory.CyclotomicAnchorRigidity
public import Nyll.AnabelianGeometry.KummerTheory.FinitelyGeneratedPowerDivisibility
public import Nyll.AnabelianGeometry.KummerTheory.KummerFaithfulSeparation
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedCharZero
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Prime-power Kummer classes and cyclotomic coordinates

The finite Kummer classes over finitely generated characteristic-zero fields
have the exact prime-to-order kernel. At cyclotomic anchors they determine the
common inertia coefficient and then the remaining affine coordinates.
-/

@[expose] public section

open scoped BigOperators
open Padic _root_.KummerTheory

namespace AnabelianGeometry.KummerTheory

universe u

variable {K : Type u} [Field K]
variable {p : ℕ} [Fact p.Prime]

/-- The finite Kummer class of a unit, before choosing a cohomological
realization of the power-class quotient. -/
def finitePowerClass (m : ℕ) :
    Kˣ →* Kˣ ⧸ (powMonoidHom m : Kˣ →* Kˣ).range :=
  QuotientGroup.mk' _

/-- Reduction of a Kummer cocycle comparison uses the actual root of unity
coboundary, with no assumption that the base field contains it. -/
theorem finitePowerClass_eq_of_cohomologous_rootQuotients
    {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (m : ℕ) (a b : Kˣ) (r s ζ : Ωˣ)
    (hr : r ^ m = Units.map (algebraMap K Ω).toMonoidHom a)
    (hs : s ^ m = Units.map (algebraMap K Ω).toMonoidHom b)
    (hζ : ζ ^ m = 1)
    (h : ∀ σ : Gal(Ω/K), rootQuotient r σ / rootQuotient s σ = rootQuotient ζ σ) :
    finitePowerClass m a = finitePowerClass m b := by
  obtain ⟨d, hd⟩ := exists_power_of_rootCocycles_cohomologous m a b r s ζ hr hs hζ h
  exact QuotientGroup.eq_iff_div_mem.mpr ⟨d, hd⟩

/-- Integral representatives of the same residue act by the same power
on a finite Kummer class. -/
theorem finitePowerClass_zpow_eq_of_zmod_eq (m : ℕ) (a : Kˣ) {e f : ℤ}
    (h : (e : ZMod m) = (f : ZMod m)) :
    finitePowerClass m a ^ e = finitePowerClass m a ^ f := by
  have hcast : ((e - f : ℤ) : ZMod m) = 0 := by rw [Int.cast_sub, h, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (e - f) m).mp hcast
  change ((a ^ e : Kˣ) : Kˣ ⧸ (powMonoidHom m : Kˣ →* Kˣ).range) =
    ((a ^ f : Kˣ) : Kˣ ⧸ (powMonoidHom m : Kˣ →* Kˣ).range)
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨a ^ c, ?_⟩
  change (a ^ c) ^ m = a ^ e / a ^ f
  rw [div_eq_mul_inv, ← zpow_sub, hc, mul_comm (m : ℤ) c, zpow_mul, zpow_natCast]
variable [CharZero K]

/-- A unit admitting roots of every prime-power order in a finitely generated
characteristic-zero field has finite order. -/
theorem isOfFinOrder_of_forall_primePower_roots
    (hfg : Field.FG K) (a : Kˣ)
    (h : ∀ n : ℕ, ∃ b : Kˣ, b ^ (p ^ n) = a) :
    IsOfFinOrder a := by
  by_contra ha
  obtain ⟨M, hM⟩ := fg_exists_power_divisibility_bound hfg a ha
  have hp : Nat.Prime p := Fact.out
  let n := (M : ℕ)
  obtain ⟨b, hb⟩ := h n
  let d : ℕ+ := ⟨p ^ n, pow_pos hp.pos n⟩
  have hpow : a ^ (1 : ℤ) = b ^ (d : ℕ) := by
    change a ^ (1 : ℤ) = b ^ (p ^ n)
    rw [zpow_one]
    exact hb.symm
  have hdiv : (p ^ n : ℕ) ∣ (M : ℕ) := by
    have hi := hM 1 d b hpow
    rw [one_mul] at hi
    exact_mod_cast hi
  exact (not_le_of_gt (Nat.lt_pow_self hp.one_lt : n < p ^ n))
    (Nat.le_of_dvd M.pos hdiv)

/-- The kernel of all the prime-power Kummer classes consists exactly
of roots of unity of order prime to the chosen prime. -/
theorem forall_primePower_roots_iff
    (hfg : Field.FG K) (a : Kˣ) :
    (∀ n : ℕ, ∃ b : Kˣ, b ^ (p ^ n) = a) ↔
      IsOfFinOrder a ∧ p.Coprime (orderOf a) := by
  have hp : Nat.Prime p := Fact.out
  constructor
  · intro h
    have ha := isOfFinOrder_of_forall_primePower_roots (p := p) hfg a h
    have : Algebra.EssFiniteType ℚ K := FieldTheory.essFiniteType_rat_of_fg K hfg
    have : Finite (CommGroup.torsion Kˣ) :=
      FieldTheory.finite_torsion_units_of_essFiniteType_rat K
    let C := Nat.card (CommGroup.torsion Kˣ)
    have hC : C ≠ 0 := Nat.card_pos.ne'
    obtain ⟨b, hb⟩ := h (C.factorization p)
    have hbp : IsOfFinOrder (b ^ (p ^ C.factorization p)) := by
      rw [hb]
      exact ha
    have hbt : IsOfFinOrder b :=
      (isOfFinOrder_pow.mp hbp).resolve_right (pow_ne_zero _ hp.ne_zero)
    have hbC : b ^ C = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((CommGroup.torsion Kˣ).orderOf_dvd_natCard ((CommGroup.mem_torsion b).mpr hbt))
    have haC : a ^ (ordCompl[p] C) = 1 := by
      rw [← hb, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
      exact hbC
    refine ⟨ha, hp.coprime_iff_not_dvd.mpr ?_⟩
    intro hdiv
    exact Nat.not_dvd_ordCompl hp hC (hdiv.trans (orderOf_dvd_iff_pow_eq_one.mpr haC))
  · rintro ⟨_, ha⟩ n
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (ha.pow_left n)
    exact ⟨a ^ k, (pow_right_comm a k (p ^ n)).trans hk⟩

/-- Equality at every finite Kummer level makes the quotient of two units
a root of unity of order prime to the chosen prime. -/
theorem primeToOrder_div_of_forall_finitePowerClass_eq
    (hfg : Field.FG K) (a b : Kˣ)
    (h : ∀ n : ℕ, finitePowerClass (p ^ n) a = finitePowerClass (p ^ n) b) :
    IsOfFinOrder (a / b) ∧ p.Coprime (orderOf (a / b)) := by
  apply (forall_primePower_roots_iff (p := p) hfg (a / b)).mp
  intro n
  have hmem : a / b ∈ (powMonoidHom (p ^ n) : Kˣ →* Kˣ).range :=
    QuotientGroup.eq_iff_div_mem.mp (h n)
  exact hmem
/-- Equality of a nontorsion class with its adic scalar multiple at every
finite Kummer level forces the scalar to be one. -/
theorem padic_eq_one_of_forall_finitePowerClass_eq_zpow
    (hfg : Field.FG K) (a : Kˣ) (ha : ¬ IsOfFinOrder a)
    (u : ℤ_[p]) (e : ℕ → ℤ)
    (he : ∀ n, (e n : ZMod (p ^ n)) = PadicInt.toZModPow n u)
    (h : ∀ n, finitePowerClass (p ^ n) a = finitePowerClass (p ^ n) a ^ e n) :
    u = 1 := by
  obtain ⟨M, hM⟩ := fg_exists_power_divisibility_bound hfg a ha
  have hp : Nat.Prime p := Fact.out
  have hzero : (u - 1) * ((M : ℤ) : ℤ_[p]) = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    let d : ℕ+ := ⟨p ^ n, pow_pos hp.pos n⟩
    have hclass : finitePowerClass (p ^ n) (a ^ (e n - 1)) = 1 := by
      rw [map_zpow, zpow_sub, zpow_one, ← h n, mul_inv_cancel]
    have hmem : a ^ (e n - 1) ∈ (powMonoidHom (p ^ n) : Kˣ →* Kˣ).range :=
      (QuotientGroup.eq_one_iff _).mp hclass
    obtain ⟨b, hb⟩ := hmem
    have hpow : a ^ (e n - 1) = b ^ (d : ℕ) := by
      change a ^ (e n - 1) = b ^ (p ^ n)
      exact hb.symm
    have hdiv : ((p ^ n : ℕ) : ℤ) ∣ (e n - 1) * (M : ℤ) := by
      change (d : ℤ) ∣ (e n - 1) * (M : ℤ)
      exact hM (e n - 1) d b hpow
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((e n - 1) * (M : ℤ)) (p ^ n)).mpr
      hdiv
    rw [Int.cast_mul, Int.cast_sub, Int.cast_one, he n] at hz
    simpa only [map_mul, map_sub, map_one, map_intCast, map_zero] using hz
  have hMne : ((M : ℤ) : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (by
    exact_mod_cast M.ne_zero)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hMne)

/-- The nontrivial powers of a primitive root give units by subtracting
each power from one. -/
def primitiveRootComplementUnit {n : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ (n + 1)) (i : Fin n) : Kˣ :=
  Units.mk0 (1 - ζ ^ (i.val + 1)) (by
    intro hzero
    have hpow := (sub_eq_zero.mp hzero).symm
    have hle := Nat.le_of_dvd (Nat.succ_pos i.val) (hζ.dvd_of_pow_eq_one _ hpow)
    exact (Nat.not_le_of_gt (Nat.succ_lt_succ i.isLt)) hle)

/-- A permutation of the nontrivial roots of unity does not change their
Kummer product. If it acts on the individual classes by the same adic
coefficient, that coefficient is one. -/
theorem padic_eq_one_of_primitiveRootComplement_classes
    (hfg : Field.FG K) {n : ℕ} (hn : 1 < n + 1) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (n + 1)) (σ : Equiv.Perm (Fin n))
    (u : ℤ_[p]) (e : ℕ → ℤ)
    (he : ∀ j, (e j : ZMod (p ^ j)) = PadicInt.toZModPow j u)
    (h : ∀ j i, finitePowerClass (p ^ j) (primitiveRootComplementUnit hζ (σ i)) =
      finitePowerClass (p ^ j) (primitiveRootComplementUnit hζ i) ^ e j) :
    u = 1 := by
  let a : Kˣ := ∏ i, primitiveRootComplementUnit hζ i
  have ha : (a : K) = (n : K) + 1 := by
    change (Units.coeHom K) (∏ i, primitiveRootComplementUnit hζ i) = _
    rw [map_prod]
    change (∏ i : Fin n, (1 - ζ ^ (i.val + 1))) = _
    exact (Finset.prod_range (n := n) (fun i : ℕ => 1 - ζ ^ (i + 1))).symm.trans
      hζ.prod_one_sub_pow_eq_order
  have hainf : ¬ IsOfFinOrder a := by
    intro hfinite
    obtain ⟨j, hj, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfinite
    have hfield : ((n : K) + 1) ^ j = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, ha] using
        congrArg Units.val hpow
    have hnat : (n + 1) ^ j = 1 := by exact_mod_cast hfield
    exact (ne_of_gt (Nat.one_lt_pow hj.ne' hn)) hnat
  apply padic_eq_one_of_forall_finitePowerClass_eq_zpow hfg a hainf u e he
  intro j
  let q : Kˣ →* Kˣ ⧸ (powMonoidHom (p ^ j) : Kˣ →* Kˣ).range :=
    finitePowerClass (K := K) (p ^ j)
  let b : Fin n → Kˣ := primitiveRootComplementUnit hζ
  have hprod : q (∏ i, b i) = ∏ i, q (b i) := map_prod q b Finset.univ
  change q (∏ i, b i) = q (∏ i, b i) ^ e j
  calc
    q (∏ i, b i) = ∏ i, q (b i) := hprod
    _ = ∏ i, q (b (σ i)) := (Equiv.prod_comp σ (fun i : Fin n => q (b i))).symm
    _ = ∏ i, q (b i) ^ e j := Finset.prod_congr rfl (fun i _ => h j i)
    _ = (∏ i, q (b i)) ^ e j := Finset.prod_zpow (fun i => q (b i)) Finset.univ (e j)
    _ = q (∏ i, b i) ^ e j :=
      congrArg (fun x : Kˣ ⧸ (powMonoidHom (p ^ j) : Kˣ →* Kˣ).range => x ^ e j)
        hprod.symm

/-- The complement of a distinct coordinate in a nonzero affine anchor
is a unit. -/
def affineComplementUnit (a z : K) (hz : z ≠ 0) (ha : a ≠ z) : Kˣ :=
  Units.mk0 (1 - a / z) (by
    intro h
    have heq := (div_eq_iff hz).mp (sub_eq_zero.mp h).symm
    exact ha (heq.trans (one_mul _)))

omit [CharZero K] in
private theorem affineComparison_of_complements {a b z : K}
    (hz : z ≠ 0) (ha : a ≠ z) (hb : b ≠ z) :
    let η : Kˣ := affineComplementUnit b z hz hb / affineComplementUnit a z hz ha
    b = (η : K) * a + (1 - (η : K)) * z := by
  let η : K :=
    ((affineComplementUnit b z hz hb / affineComplementUnit a z hz ha : Kˣ) : K)
  have hmul : η * (1 - a / z) = 1 - b / z := by
    dsimp only [η]
    rw [Units.val_div_eq_div_val]
    exact div_mul_cancel₀ _ (affineComplementUnit a z hz ha).ne_zero
  have hscaled := congrArg (fun x : K => x * z) hmul
  simp only [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hz] at hscaled
  change b = η * a + (1 - η) * z
  linear_combination hscaled

/-- After the common inertia coefficient is one, finite Kummer equality
at three cyclotomic anchors determines the remaining affine coordinate. -/
theorem eq_of_finitePowerClass_primitiveRoot_anchor_complements
    (hfg : Field.FG K) {n : ℕ} (hm : 2 < p ^ n)
    {a b ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : ∀ z ∈ ({1, ζ, ζ ^ 2} : Set K), a ≠ z)
    (hb : ∀ z ∈ ({1, ζ, ζ ^ 2} : Set K), b ≠ z)
    (h : ∀ (z : K) (hz : z ∈ ({1, ζ, ζ ^ 2} : Set K)) (hnz : z ≠ 0) (j : ℕ),
      finitePowerClass (p ^ j) (affineComplementUnit b z hnz (hb z hz)) =
        finitePowerClass (p ^ j) (affineComplementUnit a z hnz (ha z hz))) :
    a = b := by
  let η (z : K) (hz : z ∈ ({1, ζ, ζ ^ 2} : Set K)) (hnz : z ≠ 0) : Kˣ :=
    affineComplementUnit b z hnz (hb z hz) / affineComplementUnit a z hnz (ha z hz)
  have hunit (z : K) (hz : z ∈ ({1, ζ, ζ ^ 2} : Set K)) (hnz : z ≠ 0) :
      IsOfFinOrder (η z hz hnz) ∧ p.Coprime (orderOf (η z hz hnz)) :=
    primeToOrder_div_of_forall_finitePowerClass_eq (p := p) hfg _ _ (h z hz hnz)
  have heq (z : K) (hz : z ∈ ({1, ζ, ζ ^ 2} : Set K)) (hnz : z ≠ 0) :
      b = (η z hz hnz : K) * a + (1 - (η z hz hnz : K)) * z :=
    affineComparison_of_complements hnz (ha z hz) (hb z hz)
  have h₀ : (1 : K) ∈ ({1, ζ, ζ ^ 2} : Set K) := Set.mem_insert _ _
  have h₁ : ζ ∈ ({1, ζ, ζ ^ 2} : Set K) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have h₂ : ζ ^ 2 ∈ ({1, ζ, ζ ^ 2} : Set K) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hζne := hζ.ne_zero (by omega)
  exact eq_of_primeToOrder_affine_comparisons hm hζ
    (η 1 h₀ one_ne_zero) (η ζ h₁ hζne) (η (ζ ^ 2) h₂ (pow_ne_zero _ hζne))
    (hunit 1 h₀ one_ne_zero) (hunit ζ h₁ hζne) (hunit (ζ ^ 2) h₂ (pow_ne_zero _ hζne))
    (by simpa only [mul_one] using heq 1 h₀ one_ne_zero)
    (heq ζ h₁ hζne) (heq (ζ ^ 2) h₂ (pow_ne_zero _ hζne))

end AnabelianGeometry.KummerTheory
