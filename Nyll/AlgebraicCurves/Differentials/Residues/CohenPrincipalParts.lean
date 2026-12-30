/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.CohenResidue

/-! # The locally nilpotent part of the corrected shift

Subtract the constant term created by multiplication by a uniformizer.
On integers this is still injective. Every negative Laurent monomial
is killed by a power of the resulting operator.
-/

@[expose] public noncomputable section

open AlgebraicCurve AlgebraicCurve.Place AlgebraicCurve.Place.CompletionQuotients
open ModularCurve.Lg37 ModularCurve.KwNo6Pin ModularCurve.KwF4gRRTate

namespace AlgebraicCurve.Place.Cohen

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [PerfectField K] (v : Place K F) (S : Lg37CompletionSection v)

local notation "π" => algebraMap F v.adicCompletion v.uniformizer

omit [IsCurveOver K F] [PerfectField K] in
theorem pi_nonzero : π ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap F v.adicCompletion).injective).mpr v.uniformizer_ne_zero

omit [IsCurveOver K F] [PerfectField K] in
theorem pi_integral : π ∈ v.adicCompletionIntegers :=
  (algebraMap_mem_adicCompletionIntegers_iff v v.uniformizer).mpr v.uniformizer_mem

/-- Multiply by the parameter and remove the lifted residue. -/
def step : Module.End K v.adicCompletion :=
  lmulK v π - (constants v S).toLinearMap ∘ₗ v.completedResidue

theorem step_apply (x : v.adicCompletion) :
    step v S x = π * x - constants v S (v.completedResidue x) := rfl

local notation "T" => step v S

/-- Elements killed by an iterate of the principal part operator. -/
def principalParts : Submodule K v.adicCompletion :=
  ⨆ n : ℕ, LinearMap.ker (T ^ n)

theorem mem_parts (x : v.adicCompletion) :
    x ∈ principalParts v S ↔ ∃ n : ℕ, (T ^ n) x = 0 := by
  have mono : Monotone (fun n : ℕ => LinearMap.ker (T ^ n)) := by
    intro i j hij y hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [LinearMap.mem_ker, add_comm i, pow_add]
    change (T ^ k) ((T ^ i) y) = 0
    rw [LinearMap.mem_ker.mp hy, map_zero]
  exact Submodule.mem_iSup_of_directed _ mono.directed_le

theorem step_closed (x : v.adicCompletion) (hx : x ∈ principalParts v S) :
    π * x - constants v S (v.completedResidue x) ∈ principalParts v S := by
  obtain ⟨n, hn⟩ := (mem_parts v S x).mp hx
  refine (mem_parts v S (T x)).mpr ⟨n, ?_⟩
  change ((T ^ n * T : Module.End K v.adicCompletion) x) = 0
  rw [← pow_succ, pow_succ']
  change T ((T ^ n) x) = 0
  rw [hn, map_zero]

theorem disjoint_integers : Disjoint (adicIntegersKSubmod v) (principalParts v S) := by
  refine Submodule.disjoint_def.mpr fun x hx h => ?_
  obtain ⟨n, hn⟩ := (mem_parts v S x).mp h
  clear h
  induction n generalizing x with
  | zero => exact hn
  | succ n ih =>
    rw [pow_succ] at hn
    have e : T x = π * x := by
      have zero : v.completedResidue x = 0 := localResidueCompletion_eq_zero_of_mem_integers v hx
      rw [step_apply, zero, map_zero, sub_zero]
    change (T ^ n) (T x) = 0 at hn
    rw [e] at hn
    change x ∈ v.adicCompletionIntegers at hx
    have mem := mul_mem (pi_integral v) hx
    exact (mul_eq_zero.mp (ih _ mem hn)).resolve_left (pi_nonzero v)

theorem negative_power (n : ℕ) (c : v.ResidueField) :
    π⁻¹ ^ (n + 1) * constants v S c ∈ principalParts v S := by
  have coeff (j : ℕ) :
      v.completedResidue (π⁻¹ ^ (j + 1) * constants v S c) = aCoeff v (linearPart v S) j 1 * c := by
    rw [residue_mul_constant, residue_of_clearing v S (π⁻¹ ^ (j + 1)) j 1]
    rw [map_one, ← mul_pow, mul_inv_cancel₀ (pi_nonzero v), one_pow]
  have lower (j : ℕ) :
      π * (π⁻¹ ^ (j + 1) * constants v S c) = π⁻¹ ^ j * constants v S c := by
    rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pi_nonzero v), one_mul]
  refine (mem_parts v S _).mpr ⟨n + 1, ?_⟩
  induction n with
  | zero =>
    change T (π⁻¹ ^ (0 + 1) * constants v S c) = 0
    rw [step_apply, lower, coeff, aCoeff_zero, map_one, one_mul, pow_zero, one_mul, sub_self]
  | succ n ih =>
    rw [pow_succ T]
    change (T ^ (n + 1)) (T (π⁻¹ ^ (n + 1 + 1) * constants v S c)) = 0
    rw [step_apply, lower, coeff, aCoeff_one_eq_zero v (linearPart v S) (Nat.succ_pos n), zero_mul,
      map_zero, sub_zero]
    exact ih

theorem covers (n : ℕ) (z : lg37_completion v) :
    π⁻¹ ^ n * includeRing v z ∈ adicIntegersKSubmod v ⊔ principalParts v S := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_mul]
    exact Submodule.mem_sup_left (cohenCompletion v z).property
  | succ n ih =>
    obtain ⟨y, hy⟩ := split_constant v (linearPart v S) z
    have h := negative_power v S n (lg37_residueHat v z)
    have cancel : π⁻¹ ^ (n + 1) * π = π⁻¹ ^ n := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ (pi_nonzero v), mul_one]
    rw [hy, map_add, mul_add, map_mul, include_of, v.coe_uniformizerSubring,
      ← mul_assoc (π⁻¹ ^ (n + 1)) π, cancel]
    exact add_mem (Submodule.mem_sup_right h) (ih y)

theorem complement : IsCompl (adicIntegersKSubmod v) (principalParts v S) := by
  refine ⟨disjoint_integers v S, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨n, z, hz, _⟩ := clearing v S x
  have h := covers v S (n + 1) z
  rwa [hz, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (pi_nonzero v), one_pow, one_mul] at h

end AlgebraicCurve.Place.Cohen
