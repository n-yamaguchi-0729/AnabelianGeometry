/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.Submodule
import StacksFrontier.RingTheory.DedekindDomain.TFAE

/-!
# Module exists not Mem and free localized Module of is Integrally Closed of ring Krull Dim
le one
-/

@[expose] public section

section ProofImplementation

namespace Module

universe u

theorem
  _root_.Module.exists_notMem_and_free_localizedModule_of_isIntegrallyClosed_of_ringKrullDim_le_one
    (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (h𝔭ic : IsIntegrallyClosed (Localization.AtPrime 𝔭)) (h𝔭dim : ringKrullDim
      (Localization.AtPrime 𝔭) ≤ 1)
    (B : Type u) [AddCommGroup B] [Module A B] [Module.Finite A B] [NoZeroSMulDivisors A B] :
    ∃ f : A, f ∉ 𝔭 ∧ Module.Free (Localization.Away f) (LocalizedModule
      (Submonoid.powers f) B) := by
  let Aₚ := Localization.AtPrime 𝔭
  let : IsDedekindDomain Aₚ :=
    (Stacks.isDedekindDomain_iff_isIntegrallyClosed_ringKrullDim_le_one (R := Aₚ)).mpr
      ⟨inferInstance, h𝔭ic, h𝔭dim⟩
  let : Module.Free Aₚ (LocalizedModule 𝔭.primeCompl B) :=
    Module.free_of_finite_type_torsion_free'
  let : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  obtain ⟨f, hf, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl B) Aₚ
  exact ⟨f, hf, hfree⟩

end Module
end ProofImplementation
