/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticFamily
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Quadratic extensions outside finite subextensions

If the specialized quadratic family remains irreducible over an
intermediate field, a root generates quadratic extensions of both
the base and the intermediate field. This supplies a way to avoid
any prescribed finite set of quadratic extensions.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Irreducibility over an intermediate field supplies a root in a
separable closure whose degree is two over both fields. -/
theorem exists_adjoin_quadratic [IsSepClosure K Ω] (E : IntermediateField K Ω)
    {a : K} (h : Irreducible (quadraticFamily (algebraMap K E a))) :
    ∃ x : Ω, Module.finrank K K⟮x⟯ = 2 ∧ Module.finrank E E⟮x⟯ = 2 := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have hm := quadraticFamily_monic a
  have hi : Irreducible (quadraticFamily a) := by
    apply hm.isPrimitive.irreducible_of_irreducible_map_of_injective
      (algebraMap K E).injective
    rwa [quadraticFamily_map]
  have hd : (quadraticFamily a).degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero, quadraticFamily_natDegree]
    exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
  obtain ⟨x, hx⟩ := IsSepClosed.exists_aeval_eq_zero Ω (quadraticFamily a)
    hd (quadraticFamily_separable hi)
  have hx' : aeval x (quadraticFamily (algebraMap K E a)) = 0 := by
    rw [← quadraticFamily_map, aeval_map_algebraMap, hx]
  refine ⟨x, ?_, ?_⟩
  · rw [adjoin.finrank (show IsIntegral K x from ⟨_, hm, hx⟩),
      ← minpoly.eq_of_irreducible_of_monic hi hx hm, quadraticFamily_natDegree]
  · have hm' := quadraticFamily_monic (algebraMap K E a)
    rw [adjoin.finrank (show IsIntegral E x from ⟨_, hm', hx'⟩),
      ← minpoly.eq_of_irreducible_of_monic h hx' hm', quadraticFamily_natDegree]

/-- If every finite extension in the ambient field admits a fresh
quadratic generator from the base, the base has infinitely many
quadratic extensions in the ambient field. -/
theorem infinite_quadratic_extensions_of_adjoin
    (h : ∀ E : IntermediateField K Ω, FiniteDimensional K E →
      ∃ x : Ω, Module.finrank K K⟮x⟯ = 2 ∧ Module.finrank E E⟮x⟯ = 2) :
    Set.Infinite {F : IntermediateField K Ω | Module.finrank K F = 2} := by
  intro hf
  let S := {F : IntermediateField K Ω | Module.finrank K F = 2}
  let E := ⨆ F : S, F.val
  have : Finite S := hf
  have : ∀ F : S, FiniteDimensional K F.val := fun F ↦
    FiniteDimensional.of_finrank_pos ((show 0 < (2 : ℕ) by decide).trans_eq F.property.symm)
  have he : FiniteDimensional K E := finiteDimensional_iSup_of_finite
  obtain ⟨x, hx, hx'⟩ := h E he
  have hm : x ∈ E := (le_iSup (fun F : S ↦ F.val) ⟨K⟮x⟯, hx⟩) (mem_adjoin_simple_self K x)
  have hone : Module.finrank E E⟮x⟯ = 1 :=
    finrank_adjoin_simple_eq_one_iff.mpr (mem_bot.mpr ⟨⟨x, hm⟩, rfl⟩)
  exact (show (1 : ℕ) ≠ 2 by decide) (hone.symm.trans hx')

end HilbertianFields
