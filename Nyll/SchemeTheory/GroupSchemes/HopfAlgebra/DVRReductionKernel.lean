/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.AugmentationCongruence

/-! # Torsion in the reduction kernel of an affine group over a DVR -/

@[expose] public section

open WithConv

namespace HopfAlgebra

variable {R A : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing A] [HopfAlgebra R A]

/-- The `p`-power torsion in the kernel of reduction of an affine group over a
mixed-characteristic discrete valuation ring is killed by `p ^ v(p)`. -/
theorem pow_ramification_eq_one_of_trivial_reduction
    (p : ℕ) (hp0 : (p : R) ≠ 0)
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R)
    {f : WithConv (A →ₐ[R] R)}
    (hf : ∀ x ∈ RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom,
      f x ∈ IsLocalRing.maximalIdeal R)
    (htorsion : ∃ n : ℕ, f ^ (p ^ n) = 1) :
    f ^ (p ^ (IsDiscreteValuationRing.addVal R (p : R)).toNat) = 1 := by
  let I := RingHom.ker (Bialgebra.counitAlgHom R A).toRingHom
  let m := IsLocalRing.maximalIdeal R
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hπ
  have he : (IsDiscreteValuationRing.addVal R (p : R)).toNat = e := by
    rw [IsDiscreteValuationRing.addVal_def _ u hπ e hu, ENat.toNat_natCast]
  have hspan : (Ideal.span {(p : R)} : Ideal R) = m ^ e := by
    change Ideal.span {(p : R)} = IsLocalRing.maximalIdeal R ^ e
    rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit, hπ.maximalIdeal_eq,
      Ideal.span_singleton_pow]
  let Depth (k : ℕ) (g : WithConv (A →ₐ[R] R)) := ∀ x ∈ I, g x ∈ m ^ k
  have hcong (k : ℕ) (g : WithConv (A →ₐ[R] R)) (hg : Depth k g)
      (x : A) (hx : x ∈ I) : (g ^ p) x - (p : R) * g x ∈ m ^ (k + k) := by
    rw [pow_add]
    simpa only [nsmul_eq_mul, pow_two, toConv_ofConv] using
      (Bialgebra.convPow_apply_sub_nsmul_mem_sq_of_mem_ker_counit (m ^ k)
        g.ofConv hg p hx)
  have hstep (k : ℕ) (hk : 1 ≤ k) (g : WithConv (A →ₐ[R] R)) (hg : Depth k g) :
      Depth (k + 1) (g ^ p) := by
    intro x hx
    have hlinear : (p : R) * g x ∈ m ^ (k + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hp (hg x hx)
    have herror := Ideal.pow_le_pow_right (I := m) (show k + 1 ≤ k + k by omega)
      (hcong k g hg x hx)
    simpa only [sub_add_cancel] using (m ^ (k + 1)).add_mem herror hlinear
  have hdeepen (g : WithConv (A →ₐ[R] R)) (hgp : g ^ p = 1)
      (k : ℕ) (hk : e < k) (hg : Depth k g) : Depth (k + 1) g := by
    intro x hx
    have hx0 : Coalgebra.counit (R := R) x = 0 := hx
    have hprod : (p : R) * g x ∈ m ^ (k + k) := by
      have herr := hcong k g hg x hx
      rw [hgp, AlgHom.convOne_apply, hx0, map_zero, zero_sub] at herr
      exact (m ^ (k + k)).neg_mem_iff.mp herr
    have hle : (Ideal.span {(p : R)} : Ideal R) * Ideal.span {g x} ≤
        Ideal.span {(p : R)} * m ^ (k + 1) := calc
      _ = Ideal.span {(p : R) * g x} := Ideal.span_singleton_mul_span_singleton _ _
      _ ≤ m ^ (k + k) := (m ^ (k + k)).span_singleton_le_iff_mem.mpr hprod
      _ ≤ _ := by
        rw [hspan, ← pow_add]
        exact Ideal.pow_le_pow_right (by omega)
    exact (m ^ (k + 1)).span_singleton_le_iff_mem.mp
      ((Ideal.span_singleton_mul_right_mono hp0).mp hle)
  have hkill (g : WithConv (A →ₐ[R] R)) (hg : Depth (e + 1) g)
      (hgp : g ^ p = 1) : g = 1 := by
    have hlevels (n : ℕ) : Depth (e + 1 + n) g := by
      induction n with
      | zero => simpa only [Nat.add_zero] using hg
      | succ n ih =>
        exact hdeepen g hgp (e + 1 + n)
          ((Nat.lt_succ_self e).trans_le (Nat.le_add_right (e + 1) n)) ih
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    have hx : x - algebraMap R A (Coalgebra.counit x) ∈ I := by
      change Bialgebra.counitAlgHom R A
        (x - algebraMap R A (Coalgebra.counit x)) = 0
      simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        Bialgebra.counitAlgHom_apply, sub_self]
    have hzero : g (x - algebraMap R A (Coalgebra.counit x)) = 0 := by
      apply IsHausdorff.haus' (I := m)
      intro n
      have hmem := Ideal.pow_le_pow_right (I := m) (show n ≤ e + 1 + n by omega)
        (hlevels n _ hx)
      simpa only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.zero] using hmem
    change g.ofConv (x - algebraMap R A (Coalgebra.counit x)) = 0 at hzero
    rw [map_sub, g.ofConv.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hzero
    change g x = (1 : WithConv (A →ₐ[R] R)) x
    simpa only [AlgHom.convOne_apply, Algebra.algebraMap_self_apply] using hzero
  have hkill_torsion (n : ℕ) (g : WithConv (A →ₐ[R] R)) (hg : Depth (e + 1) g)
      (hgp : g ^ (p ^ n) = 1) : g = 1 := by
    induction n generalizing g with
    | zero => simpa only [pow_zero, pow_one] using hgp
    | succ n ih =>
      apply hkill g hg
      apply ih (g ^ p)
      · intro x hx
        exact Ideal.pow_le_pow_right (Nat.le_succ (e + 1))
          (hstep (e + 1) (by omega) g hg x hx)
      · rwa [← pow_mul, mul_comm p, ← pow_succ]
  have hraise (n : ℕ) : Depth (n + 1) (f ^ (p ^ n)) := by
    induction n with
    | zero => simpa only [Depth, Nat.zero_add, pow_zero, pow_one] using hf
    | succ n ih =>
      simpa only [pow_succ p n, pow_mul] using hstep (n + 1) (by omega) _ ih
  obtain ⟨n, hn⟩ := htorsion
  rw [he]
  apply hkill_torsion n _ (hraise e)
  rw [← pow_mul, mul_comm (p ^ e), pow_mul, hn, one_pow]

end HopfAlgebra
