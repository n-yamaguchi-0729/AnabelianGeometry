/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.CohenCompletion
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Smooth.AdicCompletion

/-! # The coefficient field of a place

A finite separable residue extension is formally étale. Its identity
lifts through the first reduction by formal smoothness, and formal
unramifiedness forces any two such lifts to agree.
-/

@[expose] public noncomputable section

open AlgebraicCurve IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

local notation "𝔪ᵥ" => maximalIdeal v.toValuationSubring

namespace ModularCurve.Lg37

/-- Completion at the maximal ideal of the place. -/
abbrev lg37_completion := AdicCompletion 𝔪ᵥ v.toValuationSubring

/-- Reduction of the completed valuation ring. -/
def lg37_residueHat : lg37_completion v →+* v.ResidueField :=
  (AdicCompletion.evalOneₐ 𝔪ᵥ).toRingHom

theorem lg37_residueHat_algebraMap (x : v.toValuationSubring) :
    lg37_residueHat v (algebraMap v.toValuationSubring (lg37_completion v) x) =
      residue v.toValuationSubring x := rfl

/-- A coefficient field in the formal completion with prescribed reduction. -/
structure Lg37CompletionSection where
  /-- A coefficient field lift over the base. -/
  lift : v.ResidueField →ₐ[K] lg37_completion v
  /-- Reduction recovers each lifted element. -/
  residueHat_lift : ∀ x, lg37_residueHat v (lift x) = x

end ModularCurve.Lg37

open ModularCurve.Lg37

namespace ModularCurve.KwNo6Pin

instance isLocalRing_completion : IsLocalRing (lg37_completion v) :=
  AdicCompletion.isLocalRing_of_fg (IsNoetherian.noetherian 𝔪ᵥ)

theorem ker_residueHat :
    RingHom.ker (lg37_residueHat v) =
      (𝔪ᵥ).map (algebraMap v.toValuationSubring (lg37_completion v)) :=
  AdicCompletion.ker_evalOneₐ_eq_map 𝔪ᵥ (IsNoetherian.noetherian 𝔪ᵥ)

theorem section_unique [FiniteDimensional K v.ResidueField] [Algebra.IsSeparable K v.ResidueField]
    (S S' : Lg37CompletionSection v) : S.lift = S'.lift := by
  have : Algebra.FormallyEtale K v.ResidueField :=
    Algebra.FormallyEtale.of_isSeparable K v.ResidueField
  let J := RingHom.ker (lg37_residueHat v)
  have complete : IsAdicComplete J (lg37_completion v) := by
    unfold J
    rw [ker_residueHat]
    exact AdicCompletion.isAdicComplete_self 𝔪ᵥ (IsNoetherian.noetherian 𝔪ᵥ)
  apply Algebra.FormallyUnramified.ext_of_iInf (I := J)
  · simpa only [smul_eq_mul, Ideal.mul_top] using
      IsHausdorff.iInf_pow_smul (inferInstance : IsHausdorff J (lg37_completion v))
  · intro x
    rw [Ideal.Quotient.eq]
    change S.lift x - S'.lift x ∈ RingHom.ker (lg37_residueHat v)
    rw [RingHom.mem_ker, map_sub, S.residueHat_lift, S'.residueHat_lift, sub_self]

end ModularCurve.KwNo6Pin

theorem AlgebraicCurve.completionSection_nonempty_generic
    [FiniteDimensional K v.ResidueField] [Algebra.IsSeparable K v.ResidueField] :
    Nonempty (Lg37CompletionSection v) := by
  have : Algebra.FormallyEtale K v.ResidueField :=
    Algebra.FormallyEtale.of_isSeparable K v.ResidueField
  obtain ⟨σ, hσ⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq
    (I := 𝔪ᵥ) (AlgHom.id K v.ResidueField)
  exact ⟨⟨σ, fun x => AlgHom.congr_fun hσ x⟩⟩
