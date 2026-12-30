module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.MemAdeleSpaceIffMemRepartitions
public import Nyll.AlgebraicCurves.Cohomology.MemPrincipalRepartitionsIffCoeMemGlobalSub

/-!
# Exists linear Equiv adele Space Quot H1
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Proofs.Exists_linearEquiv_adeleSpaceQuot_H1

open AlgebraicCurve in
theorem _root_.AlgebraicCurve.exists_linearEquiv_adeleSpaceQuot_H1 {K F : Type*} [Field K] [Field
  F] [Algebra K F]
    [HasPrincipalDivisors K F] (D : Divisor K F) :
    ∃ e : (↥(adeleSpace K F) ⧸ adeleBddPrincipal K F D) ≃ₗ[K] H1 D,
      ∀ (a : ↥(adeleSpace K F)) (ha : (a : Place K F → F) ∈ repartitions K F),
        e (Submodule.Quotient.mk a) = Submodule.Quotient.mk ⟨(a : Place K F → F), ha⟩ := by
  have same : adeleSpace K F = (Subalgebra.toSubmodule (repartitions K F)).restrictScalars K :=
    SetLike.ext fun _ => mem_adeleSpace_iff_mem_repartitions
  let e : ↥(adeleSpace K F) ≃ₗ[K] ↥(repartitions K F) :=
    LinearEquiv.ofEq _ _ same
  have transport (U : Submodule K (Place K F → F)) (V : Submodule K ↥(repartitions K F))
      (test : ∀ b : ↥(repartitions K F), b ∈ V ↔ (b : Place K F → F) ∈ U) :
      (U.comap (adeleSpace K F).subtype).map e.toLinearMap = V := by
    ext b
    rw [Submodule.mem_map, test b]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hb
      exact ⟨e.symm b, hb, e.apply_symm_apply b⟩
  have relations : (adeleBddPrincipal K F D).map e.toLinearMap =
      repartitionsOf D ⊔ principalRepartitions K F := by
    unfold adeleBddPrincipal
    rw [Submodule.map_sup]
    exact congrArg₂ (· ⊔ ·)
      (transport (adeleBdd D) (repartitionsOf D) fun _ =>
        mem_repartitionsOf_iff_coe_mem_adeleBdd)
      (transport (globalSub K F) (principalRepartitions K F) fun _ =>
        mem_principalRepartitions_iff_coe_mem_globalSub)
  refine ⟨Submodule.Quotient.equiv _ _ e relations, ?_⟩
  intro a ha
  rw [Submodule.Quotient.equiv_apply]
  rfl

end AlgebraicCurves.Cohomology.Proofs.Exists_linearEquiv_adeleSpaceQuot_H1
end ProofImplementation
