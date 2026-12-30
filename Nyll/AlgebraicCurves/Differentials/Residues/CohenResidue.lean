/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Differentials.Residues.TateTrace

/-! # Reading residues from cleared elements of the completed field

Write a completed element as a rational function plus an integer. Clearing
its pole produces a Taylor coefficient computing its residue. Comparing
two clearings by cross multiplication then allows any denominator.
-/

@[expose] public noncomputable section

open AlgebraicCurve AlgebraicCurve.Place ModularCurve.Lg37 ModularCurve.KwNo6Pin
open IsLocalRing ModularCurve.KwF4gRRTate

namespace AlgebraicCurve.Place.Cohen

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
  (S : Lg37CompletionSection v)

local notation "t" => algebraMap v.toValuationSubring (lg37_completion v) v.uniformizerSubring
local notation "π" => algebraMap F v.adicCompletion v.uniformizer

/-- Map the formal completion into the completed field. -/
def includeRing : lg37_completion v →+* v.adicCompletion :=
  v.adicCompletionIntegers.subtype.comp (cohenCompletion v).toRingHom

theorem include_of (a : v.toValuationSubring) :
    includeRing v (algebraMap v.toValuationSubring (lg37_completion v) a) =
      algebraMap F v.adicCompletion (a : F) :=
  congrArg Subtype.val (cohenCompletion_of v a)

theorem integer_preimage {x : v.adicCompletion} (hx : x ∈ v.adicCompletionIntegers) :
    ∃ z, includeRing v z = x :=
  ⟨(cohenCompletion v).symm ⟨x, hx⟩,
    congrArg Subtype.val ((cohenCompletion v).apply_symm_apply ⟨x, hx⟩)⟩

/-- The coefficient field in the adic completion. -/
def constants : v.ResidueField →ₐ[K] v.adicCompletion :=
  { (includeRing v).comp S.lift.toRingHom with
    commutes' := by
      intro c
      change includeRing v (S.lift (algebraMap K v.ResidueField c)) = _
      rw [S.lift.commutes, IsScalarTower.algebraMap_apply K v.toValuationSubring
        (lg37_completion v), include_of]
      exact (IsScalarTower.algebraMap_apply K F v.adicCompletion c).symm }

theorem constant_integral (c : v.ResidueField) :
    constants v S c ∈ v.adicCompletionIntegers :=
  (cohenCompletion v (S.lift c)).property

private theorem coeff_tail (n : ℕ) (y : lg37_completion v) :
    aCoeff v (linearPart v S) n (t ^ (n + 1) * y) = 0 := by
  have shift := aCoeff_shift_pow v (linearPart v S) 0 n (t * y)
  rw [zero_add] at shift
  rw [pow_succ, mul_assoc, shift, aCoeff_zero,
    map_mul, lg37_residueHat_algebraMap, (IsLocalRing.residue_eq_zero_iff _).mpr
      v.uniformizerSubring_mem_maximalIdeal, zero_mul]

variable [IsCurveOver K F] [PerfectField K]

theorem clearing (x : v.adicCompletion) :
    ∃ (n : ℕ) (z : lg37_completion v),
      includeRing v z = π ^ (n + 1) * x ∧ v.completedResidue x = aCoeff v (linearPart v S) n z := by
  obtain ⟨f, hf⟩ := exists_sub_mem_adicCompletionIntegers v x
  obtain ⟨y, hy⟩ := integer_preimage v hf
  obtain ⟨n, hn⟩ := v.exists_mem_poleSubmodule f
  let a : v.toValuationSubring := ⟨v.uniformizer ^ (n + 1) * f,
    v.mem_poleSubmodule.mp (v.poleSubmodule_mono (Nat.le_succ n) hn)⟩
  let z := algebraMap v.toValuationSubring (lg37_completion v) a
  refine ⟨n, z + t ^ (n + 1) * (-y), ?_, ?_⟩
  · unfold z
    rw [map_add, map_mul (includeRing v), map_pow, map_neg, hy, include_of, include_of]
    change algebraMap F v.adicCompletion (v.uniformizer ^ (n + 1) * f) +
      π ^ (n + 1) * -(algebraMap F v.adicCompletion f - x) = _
    rw [map_mul, map_pow]
    ring
  · rw [aCoeff_add, coeff_tail, add_zero]
    exact (completionResidue_eq_of_sub_mem_integers v x hf).trans
      ((localResidue_eq_resStar v S f).trans
        (resStar_of_numerator v (linearPart v S) f n a rfl))

theorem residue_of_clearing (x : v.adicCompletion) (n : ℕ) (z : lg37_completion v)
    (h : includeRing v z = π ^ (n + 1) * x) :
    v.completedResidue x = aCoeff v (linearPart v S) n z := by
  obtain ⟨m, y, hy, ey⟩ := clearing v S x
  have cross : t ^ (n + 1) * y = t ^ (m + 1) * z := by
    apply (cohenCompletion v).injective
    apply Subtype.ext
    change includeRing v (t ^ (n + 1) * y) = includeRing v (t ^ (m + 1) * z)
    rw [map_mul, map_mul, map_pow, map_pow, hy, h, include_of,
      v.coe_uniformizerSubring, mul_left_comm]
  exact ey.trans (aCoeff_eq_of_cross v (linearPart v S) cross)

theorem residue_mul_constant (x : v.adicCompletion) (c : v.ResidueField) :
    v.completedResidue (x * constants v S c) = v.completedResidue x * c := by
  obtain ⟨n, z, hz, ez⟩ := clearing v S x
  rw [residue_of_clearing v S (x * constants v S c) n (z * S.lift c) (by
    rw [map_mul, hz, mul_assoc]; rfl), coeff_mul_constant, ez]

end AlgebraicCurve.Place.Cohen
