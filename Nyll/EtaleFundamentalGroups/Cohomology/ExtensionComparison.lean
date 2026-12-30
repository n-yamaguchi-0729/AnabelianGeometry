/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.ExtensionClassesBaerSum

/-!
# Comparing representatives of a degree-one extension class

Push the first extension out along the prescribed kernel map. Naturality
identifies its class with the second extension class. Stacks 06XV then
gives an isomorphism fixing both endpoints.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v u

namespace EtaleFundamentalGroups.Cohomology

/-- Compatibility of derived extension classes gives a comparison with the
specified kernel map and identity quotient map. In particular, equal classes
have an isomorphism inducing the identity on both endpoints. -/
theorem exists_extension_comparison_of_extClass_naturality
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {K₁ K₂ Q E₁ E₂ : C} (α : K₁ ⟶ K₂)
    (i₁ : K₁ ⟶ E₁) (p₁ : E₁ ⟶ Q) (z₁ : i₁ ≫ p₁ = 0)
    (i₂ : K₂ ⟶ E₂) (p₂ : E₂ ⟶ Q) (z₂ : i₂ ≫ p₂ = 0)
    (h₁ : (ShortComplex.mk i₁ p₁ z₁).ShortExact)
    (h₂ : (ShortComplex.mk i₂ p₂ z₂).ShortExact)
    (he : h₁.extClass.comp (Ext.mk₀ α) (add_zero 1) = h₂.extClass) :
    ∃ f : E₁ ⟶ E₂, i₁ ≫ f = α ≫ i₂ ∧ f ≫ p₂ = p₁ := by
  let E : CategoryTheory.Abelian.Extension Q K₁ := ⟨E₁, i₁, p₁, z₁, h₁⟩
  let P := E.pushout α
  let j : E₁ ⟶ P.X := pushout.inl i₁ α
  have hj : i₁ ≫ j = α ≫ P.f := pushout.condition
  have hjp : j ≫ P.g = p₁ := pushout.inl_desc p₁ 0 (z₁.trans comp_zero.symm)
  let φ : ShortComplex.mk i₁ p₁ z₁ ⟶ P.toShortComplex :=
    { τ₁ := α
      τ₂ := j
      τ₃ := 𝟙 Q
      comm₁₂ := hj.symm
      comm₂₃ := hjp.trans (Category.comp_id p₁).symm }
  have hn := ShortComplex.ShortExact.extClass_naturality h₁ P.shortExact φ
  change h₁.extClass.comp (Ext.mk₀ α) (add_zero 1) =
    (Ext.mk₀ (𝟙 Q)).comp P.shortExact.extClass (zero_add 1) at hn
  have heq : P.shortExact.extClass = h₂.extClass :=
    (Ext.mk₀_id_comp P.shortExact.extClass).symm.trans (hn.symm.trans he)
  obtain ⟨e, hi, hp⟩ :=
    ((Ext.extClass_surjective_and_eq_iff_iso_and_baerSum.{w} C Q K₂).2.1
      P.X E₂ P.f P.g P.zero i₂ p₂ z₂ P.shortExact h₂).mp heq
  refine ⟨j ≫ e.hom, ?_, ?_⟩
  · rw [← Category.assoc, hj, Category.assoc, hi]
  · rw [Category.assoc, hp, hjp]

end EtaleFundamentalGroups.Cohomology
