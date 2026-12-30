/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaMovingPencil
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaPeriodWeight
public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearValue

/-! # A moving place with orbit length prime to p -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- A point fixed by a power is fixed by all multiples of that power. -/
theorem fixed_of_period_dvd {g : G} {x : X} {r t : ℕ}
    (h : g ^ r • x = x) (ht : r ∣ t) : g ^ t • x = x :=
  pow_smul_eq_iff_period_dvd.mpr ((pow_smul_eq_iff_period_dvd.mp h).trans ht)

/-- A finite collection of periodic points admits a common positive period. -/
theorem exists_common_period (g : G) (h : ∀ x : X, ∃ n : ℕ, n ≠ 0 ∧ g ^ n • x = x)
    {S : Set X} (hs : S.Finite) :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ x ∈ S, g ^ r • x = x := by
  classical
  choose n hn he using h
  refine ⟨∏ x ∈ hs.toFinset, n x, Finset.prod_ne_zero_iff.mpr (fun x _ => hn x), ?_⟩
  intro x hx
  exact fixed_of_period_dvd (he x) (Finset.dvd_prod_of_mem n (hs.mem_toFinset.mpr hx))

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {d n p : ℕ}

attribute [local instance]
  SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
  SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor

/-- A scalar fiber stable by a prime-to-p power has a prime-to-p orbit.
If the scalar itself moves then so does every point of that fiber. -/
theorem exists_coprime_place_orbit (hp : p.Prime) (g : SemilinearAut K F)
    (hperiod : ∀ P : Place K F, ∃ r : ℕ, r ≠ 0 ∧ g ^ r • P = P)
    {R : Place K F} (hr : g • R = R) {f : F} (hf : g • f = f)
    {a : K} (ha : SemilinearAut.baseAut g a ≠ a)
    (hn : p.Coprime n) (han : SemilinearAut.baseAut (g ^ n) a = a)
    (hd : p.Coprime d)
    (he : let E := divOf (f - algebraMap K F a) + Finsupp.single R (d : ℤ)
          E.degree = (d : ℤ) ∧ ∀ P ∈ E.support, P.HasValue f a) :
    ∃ (P : Place K F) (m : ℕ), p.Coprime m ∧ g ^ m • P = P ∧ g • P ≠ P := by
  let h := g ^ n
  let E := divOf (f - algebraMap K F a) + Finsupp.single R (d : ℤ)
  have hp' (P : Place K F) : 0 < period h P := by
    obtain ⟨r, hne, hfix⟩ := hperiod P
    have hh : h ^ r • P = P := by
      rw [show h = g ^ n from rfl, ← pow_mul]
      exact fixed_of_period_dvd hfix (dvd_mul_left r n)
    exact Nat.pos_of_dvd_of_pos (pow_smul_eq_iff_period_dvd.mp hh) (Nat.pos_of_ne_zero hne)
  have hr' : h • R = R := fixed_of_period_dvd (r := 1) (by rwa [pow_one]) (one_dvd n)
  have hf' : h • f = f := fixed_of_period_dvd (r := 1) (by rwa [pow_one]) (one_dvd n)
  have hs : h • (f - algebraMap K F a) = f - algebraMap K F a := by
    rw [smul_sub, hf', SemilinearAut.smul_algebraMap, han]
  have hw (P : Place K F) : E (h • P) = E P := by
    have hd' := SemilinearAut.divisor_smul_apply_smul h (Finsupp.single R (d : ℤ)) P
    rw [SemilinearAut.smul_single, hr'] at hd'
    unfold E
    rw [add_apply, add_apply, hd', divOf_coeff, divOf_coeff]
    exact congrArg (· + _) ((congrArg (h • P).ord hs.symm).trans (SemilinearAut.ord_smul h P _))
  have ht (P) (hx : P ∈ E.support) : h • P ∈ E.support :=
    Finsupp.mem_support_iff.mpr ((hw P).symm ▸ Finsupp.mem_support_iff.mp hx)
  have hw' : ¬ (p : ℤ) ∣ ∑ P ∈ E.support, E P := by
    have hd' : degree E = d := he.1
    rw [degree_eq_sum] at hd'
    simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at hd'
    rw [hd', Int.natCast_dvd_natCast]
    exact hp.coprime_iff_not_dvd.mp hd
  obtain ⟨P, hP, hc⟩ := exists_coprime_period_of_weight hp h hp' E hw E.support ht hw'
  refine ⟨P, n * period h P, hn.mul_right hc, ?_, ?_⟩
  · rw [pow_mul]
    exact pow_period_smul h P
  · intro hfix
    have hy := (he.2 P hP).semilinear_smul g
    rw [hfix, hf] at hy
    exact ha (hy.unique (he.2 P hP))

end AlgebraicCurve.Divisor.ThetaCycle
