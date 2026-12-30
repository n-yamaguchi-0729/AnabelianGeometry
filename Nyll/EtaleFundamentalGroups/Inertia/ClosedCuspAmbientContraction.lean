/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationLocalizedBaseDecomposition

/-! # Normalization prime contraction in the common ambient field -/

@[expose] public section

noncomputable section

open SchemeTheory

namespace EtaleFundamentalGroups.Inertia

/-- The given prime is the contraction in the original ambient field. -/
def NormalizationPrimeContractsAlongAmbient
    {A R Ω : Type*} [CommRing A] [CommRing R] [Field Ω]
    [Algebra A Ω] [Algebra R Ω]
    (P : Ideal (normalizationCommAlgCat A Ω))
    (Q : Ideal (normalizationCommAlgCat R Ω)) : Prop :=
  ∀ a : normalizationCommAlgCat A Ω,
    a ∈ P ↔ ∃ z ∈ Q,
      normalizationCommAlgInclusion R Ω z = normalizationCommAlgInclusion A Ω a

/-- A normalization homomorphism inducing the original ambient inclusion
contracts the prime according to its actual ambient values. -/
theorem normalizationPrimeContractsAlongAmbient_comap
    {A R Ω : Type*} [CommRing A] [CommRing R] [Field Ω]
    [Algebra A Ω] [Algebra R Ω]
    (f : normalizationCommAlgCat A Ω →+* normalizationCommAlgCat R Ω)
    (hf : ∀ a, normalizationCommAlgInclusion R Ω (f a) = normalizationCommAlgInclusion A Ω a)
    (Q : Ideal (normalizationCommAlgCat R Ω)) :
    NormalizationPrimeContractsAlongAmbient (Q.comap f) Q := by
  intro a
  constructor
  · intro ha
    exact ⟨f a, ha, hf a⟩
  · rintro ⟨z, hz, hza⟩
    have h : f a = z := Subtype.ext ((hf a).trans hza.symm)
    change f a ∈ Q
    exact h.symm ▸ hz

/-- Changing the arithmetic chart by a map preserving ambient values
preserves the literal contraction of the same geometric prime. -/
theorem NormalizationPrimeContractsAlongAmbient.comap
    {A B R Ω : Type*} [CommRing A] [CommRing B] [CommRing R] [Field Ω]
    [Algebra A Ω] [Algebra B Ω] [Algebra R Ω]
    {P : Ideal (normalizationCommAlgCat B Ω)}
    {Q : Ideal (normalizationCommAlgCat R Ω)}
    (h : NormalizationPrimeContractsAlongAmbient P Q)
    (f : normalizationCommAlgCat A Ω →+* normalizationCommAlgCat B Ω)
    (hf : ∀ a, normalizationCommAlgInclusion B Ω (f a) = normalizationCommAlgInclusion A Ω a) :
    NormalizationPrimeContractsAlongAmbient (P.comap f) Q := by
  intro a
  change f a ∈ P ↔ _
  rw [← hf a]
  exact h (f a)

/-- Two contraction constructions with the same ambient values give the
same prime in the original normalization. -/
theorem NormalizationPrimeContractsAlongAmbient.unique
    {A R Ω : Type*} [CommRing A] [CommRing R] [Field Ω]
    [Algebra A Ω] [Algebra R Ω]
    {P P' : Ideal (normalizationCommAlgCat A Ω)}
    {Q : Ideal (normalizationCommAlgCat R Ω)}
    (h : NormalizationPrimeContractsAlongAmbient P Q)
    (h' : NormalizationPrimeContractsAlongAmbient P' Q) : P = P' :=
  Ideal.ext fun a => (h a).trans (h' a).symm

end EtaleFundamentalGroups.Inertia
