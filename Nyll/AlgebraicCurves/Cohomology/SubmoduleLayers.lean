/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Basic

/-! # Dimensions of quotients between nested submodules -/

public section

open Module
namespace AlgebraicCurves.Cohomology.SubmoduleLayers

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

/-- The part of the larger space surviving reduction modulo the smaller one. -/
abbrev Layer (A B : Submodule K X) := ↥B ⧸ A.comap B.subtype

theorem finrank_quotient_chain {A B C : Submodule K X} (hAB : A ≤ B) (hBC : B ≤ C)
    [Module.Finite K (Layer B C)] [Module.Finite K (Layer A B)] :
    Module.Finite K (Layer A C) ∧
      finrank K (Layer A C) = finrank K (Layer B C) + finrank K (Layer A B) := by
  let S := A.comap C.subtype
  let T := B.comap C.subtype
  let f := S.mkQ.comp (Submodule.inclusion hBC)
  have kernel : LinearMap.ker f = A.comap B.subtype := by
    rw [show f = S.mkQ.comp (Submodule.inclusion hBC) from rfl, LinearMap.ker_comp,
      Submodule.ker_mkQ]; rfl
  have image : LinearMap.range f = T.map S.mkQ := by
    have inside : LinearMap.range (Submodule.inclusion hBC) = T := by
      ext x
      constructor
      · rintro ⟨b, rfl⟩
        exact b.property
      · intro hx
        exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
    unfold f
    rw [LinearMap.range_comp, inside]
  let left : Layer A B ≃ₗ[K] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ kernel.symm).trans f.quotKerEquivRange
  let right : ((C ⧸ S) ⧸ LinearMap.range f) ≃ₗ[K] Layer B C :=
    (Submodule.quotEquivOfEq _ _ image).trans
      (Submodule.quotientQuotientEquivQuotient S T (Submodule.comap_mono hAB))
  have : Module.Finite K (LinearMap.range f) := Module.Finite.equiv left
  have : Module.Finite K ((C ⧸ S) ⧸ LinearMap.range f) := Module.Finite.equiv right.symm
  have finite : Module.Finite K (C ⧸ S) := Module.Finite.of_submodule_quotient (LinearMap.range f)
  refine ⟨finite, ?_⟩
  rw [← right.finrank_eq, left.finrank_eq]
  exact (Submodule.finrank_quotient_add_finrank (LinearMap.range f)).symm

private noncomputable def diamond (A B : Submodule K X) :
    Layer (A ⊓ B) A ≃ₗ[K] Layer B (A ⊔ B) :=
  LinearMap.quotientInfEquivSupQuotient A B

/-- Passing to sums with a fixed subspace loses exactly the increase of the intersections. -/
theorem layer_sup {A B : Submodule K X} (h : A ≤ B) (G : Submodule K X)
    [Module.Finite K (Layer A B)] [Module.Finite K ↥(B ⊓ G)] :
    Module.Finite K (Layer (A ⊔ G) (B ⊔ G)) ∧
      finrank K (Layer A B) + finrank K ↥(A ⊓ G) =
        finrank K (Layer (A ⊔ G) (B ⊔ G)) + finrank K ↥(B ⊓ G) := by
  let W := B ⊓ G ⊔ A
  have lo : A ≤ W := le_sup_right
  have hi : W ≤ B := sup_le inf_le_left h
  let upper := diamond B (A ⊔ G)
  have cut : B ⊓ (A ⊔ G) = W := by
    unfold W
    rw [inf_comm, sup_inf_assoc_of_le _ h, inf_comm G B, sup_comm A]
  have join : B ⊔ (A ⊔ G) = B ⊔ G := by rw [← sup_assoc, sup_eq_left.mpr h]
  rw [cut, join] at upper
  let lower := diamond (B ⊓ G) A
  have meet : B ⊓ G ⊓ A = A ⊓ G := by rw [inf_right_comm, inf_eq_right.mpr h]
  rw [meet] at lower
  have small : A ⊓ G ≤ B ⊓ G := inf_le_inf_right _ h
  have lowDim := Submodule.finrank_quotient_add_finrank ((A ⊓ G).comap (B ⊓ G).subtype)
  change finrank K (Layer (A ⊓ G) (B ⊓ G)) + _ = _ at lowDim
  rw [(Submodule.comapSubtypeEquivOfLe small).finrank_eq, lower.finrank_eq] at lowDim
  have : Module.Finite K (Layer A W) := Module.Finite.equiv lower
  have : Module.Finite K (Layer W B) :=
    Module.Finite.of_surjective (Submodule.factor (Submodule.comap_mono
      (f := B.subtype) lo)) (Submodule.factor_surjective _)
  refine ⟨Module.Finite.equiv upper, ?_⟩
  rw [(finrank_quotient_chain lo hi).2, upper.finrank_eq, add_assoc, lowDim]

end AlgebraicCurves.Cohomology.SubmoduleLayers
