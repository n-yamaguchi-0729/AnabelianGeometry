/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.SpectralComparison
public import Nyll.NeukirchUchida.Local.Rigidity.Scalar
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.Basic

/-! # Discreteness and the residue prime in the ambient norm -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField WithZero Rigidity
open scoped ValuativeRel

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- On a finite level one can read strict inequalities in the ambient norm. -/
theorem levelValue_lt {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]
    (i : E →ₐ[K] A) (x : E) :
    let _ := ambientNorm K A
    levelValue K E x < 1 ↔ ‖i x‖ < 1 := by
  intro nA
  have h : levelValue K E 1 ≤ levelValue K E x ↔ ‖i 1‖ ≤ ‖i x‖ := levelValue_le i 1 x
  rw [map_one, map_one, norm_one] at h
  exact lt_iff_not_ge.trans ((not_congr h).trans lt_iff_not_ge.symm)

/-- Pick an element of greatest norm strictly below one on any finite level. -/
theorem exists_parameter (E : FiniteGaloisIntermediateField K A) :
    let _ := ambientNorm K A
    ∃ π : E, Parameter E A π := by
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let _ : TopologicalSpace E := inferInstance
  intro nA
  obtain ⟨π, hπ⟩ := localIntegerValuation_surjective E (exp (-1))
  change levelValue K E π = exp (-1) at hπ
  have hπ₀ := (levelValue K E).ne_zero_iff.mp (hπ.trans_ne exp_ne_zero)
  refine ⟨π, norm_pos_iff.mpr ((map_ne_zero _).mpr hπ₀), ?_, ?_⟩
  · apply (levelValue_lt E.toIntermediateField.val π).mp
    rw [hπ, ← exp_zero, exp_lt_exp]
    decide
  intro x hx
  apply (levelValue_le E.toIntermediateField.val x π).mp
  have h := (levelValue_lt E.toIntermediateField.val x).mpr hx
  rw [hπ]
  by_cases hz : levelValue K E x = 0
  · rw [hz]; exact zero_le
  rw [← log_le_log hz exp_ne_zero, log_exp]
  rw [← log_lt_log hz one_ne_zero, log_one] at h
  omega

private theorem exists_residue_prime (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ∃ p : ℕ, p.Prime ∧ localIntegerValuation K p < 1 := by
  let F : DiscreteValuationField.LocalField K :=
    { toCompleteDVF := localCompleteDVF K
      residueFinite := inferInstanceAs (Finite 𝓀[K]) }
  refine ⟨F.residueCharacteristic, F.residueCharacteristic_prime, ?_⟩
  have h : ValuativeRel.valuation K F.residueCharacteristic < 1 :=
    F.valuation_natCast_residueCharacteristic_lt_one
  have ht := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).strictMono h
  rwa [map_one] at ht

private theorem level_prime (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ p : ℕ, p.Prime ∧ levelValue K E p < 1 := by
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  exact exists_residue_prime E

/-- In the ambient norm the residue prime of the ground field is small. -/
theorem small_prime (K A : Type*) [Field K] [Field A] [Algebra K A]
    [Algebra.IsAlgebraic K A] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    let _ := ambientNorm K A
    ∃ p : ℕ, p.Prime ∧ ‖(p : A)‖ < 1 := by
  intro nA
  obtain ⟨p, hp, hv⟩ := level_prime K K
  have ht := (levelValue_lt (Algebra.ofId K A) (p : K)).mp hv
  rw [map_natCast] at ht
  exact ⟨p, hp, ht⟩

end Nyll.NeukirchUchida.Local
