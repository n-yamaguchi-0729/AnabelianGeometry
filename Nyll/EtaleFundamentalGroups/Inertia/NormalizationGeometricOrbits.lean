/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueEvaluation
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueConstantDecomposition

/-!
# Geometric transitivity with the original residue embedding

Equal coefficient evaluations in the prescribed constant closure give an
original Galois displacement with trivial constant label. The correction
uses exactly the finite constant field selected by the same normalization
prime. No rationality over the original base field is required.
-/

@[expose] public section

noncomputable section

open SchemeTheory
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] normalizationCommAlgGaloisAction

variable (k A F κ Ω : Type u)
  [Field k] [CommRing A] [IsIntegrallyClosed A] [Field F] [Field κ] [Field Ω]
  [Algebra k A] [Algebra.FiniteType k A] [Algebra k F]
  [Algebra k κ] [Algebra k Ω] [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]

/-- The original normalization is geometrically transitive over an actual
affine geometric point. Equality is equality of the prescribed residue
embeddings, rather than only equality of their contracted prime ideals. -/
theorem normalizationPrime_exists_geometric_smul_of_residue_eq
    (Q Q' : PrimeSpectrum (normalizationCommAlgCat A Ω))
    [Q.asIdeal.IsMaximal] [Q'.asIdeal.IsMaximal]
    (h : normalizationResidueConstantMap k A κ Ω Q.asIdeal =
      normalizationResidueConstantMap k A κ Ω Q'.asIdeal) :
    ∃ σ : Gal(Ω/F), (σ.restrictScalars k).restrictNormal κ = 1 ∧ σ • Q = Q' := by
  have hunder : Q.comap (algebraMap A (normalizationCommAlgCat A Ω)) =
      Q'.comap (algebraMap A (normalizationCommAlgCat A Ω)) := by
    apply PrimeSpectrum.ext
    change Q.asIdeal.under A = Q'.asIdeal.under A
    rw [← normalizationResidueConstantMap_ker k A κ Ω Q.asIdeal,
      ← normalizationResidueConstantMap_ker k A κ Ω Q'.asIdeal]
    exact congrArg (fun f : A →ₐ[k] κ => RingHom.ker f.toRingHom) h
  obtain ⟨σ, hσ⟩ := normalizationPrime_exists_smul_of_base_eq A F Ω Q Q' hunder
  have hσQ : σ • Q.asIdeal = Q'.asIdeal := by
    simpa only [PrimeSpectrum.asIdeal_smul] using congrArg PrimeSpectrum.asIdeal hσ
  let δ := (σ.restrictScalars k).restrictNormal κ
  have hδ : δ ∈ (normalizationResidueConstantField k A κ Ω Q.asIdeal).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ δ).mpr
    intro x hx
    obtain ⟨a, ha⟩ := normalizationResidueConstantPoint_surjective k A κ Ω Q.asIdeal ⟨x, hx⟩
    have hax : normalizationResidueConstantMap k A κ Ω Q.asIdeal a = x :=
      congrArg (fun z : normalizationResidueConstantField k A κ Ω Q.asIdeal => (z : κ)) ha
    have hvalue := normalizationResidueConstantMap_smul k A κ Ω Q.asIdeal F
      Q'.asIdeal σ hσQ a
    calc
      δ x = δ (normalizationResidueConstantMap k A κ Ω Q.asIdeal a) := congrArg δ hax.symm
      _ = normalizationResidueConstantMap k A κ Ω Q'.asIdeal a := hvalue.symm
      _ = normalizationResidueConstantMap k A κ Ω Q.asIdeal a :=
        congrArg (fun f : A →ₐ[k] κ => f a) h.symm
      _ = x := hax
  obtain ⟨d, hd⟩ := exists_normalizationDecomposition_lift_selected_constants
    k A F κ Ω Q.asIdeal δ hδ
  have hdQ : d.val ∈ MulAction.stabilizer Gal(Ω/F) Q := by
    change d.val • Q = Q
    apply PrimeSpectrum.ext
    change d.val • Q.asIdeal = Q.asIdeal
    exact d.property
  let ρ : Gal(Ω/F) →* Gal(κ/k) :=
    (AlgEquiv.restrictNormalHom κ).comp (AlgEquiv.restrictScalarsHom k)
  have hlabel : ρ d.val = ρ σ := hd
  refine ⟨σ * d.val⁻¹, ?_, ?_⟩
  · change ρ (σ * d.val⁻¹) = 1
    rw [map_mul, map_inv, hlabel, mul_inv_cancel]
  · rw [mul_smul]
    exact (congrArg (fun T : PrimeSpectrum (normalizationCommAlgCat A Ω) => σ • T)
      ((MulAction.stabilizer Gal(Ω/F) Q).inv_mem hdQ)).trans hσ

/-- The original coefficient embedding identifies exactly the geometric
Galois orbit of the closed normalization prime. -/
theorem normalizationResidueConstantMap_eq_iff_geometric_smul
    (Q Q' : PrimeSpectrum (normalizationCommAlgCat A Ω))
    [Q.asIdeal.IsMaximal] [Q'.asIdeal.IsMaximal] :
    normalizationResidueConstantMap k A κ Ω Q.asIdeal =
        normalizationResidueConstantMap k A κ Ω Q'.asIdeal ↔
      ∃ σ : Gal(Ω/F), (σ.restrictScalars k).restrictNormal κ = 1 ∧ σ • Q = Q' := by
  constructor
  · exact normalizationPrime_exists_geometric_smul_of_residue_eq k A F κ Ω Q Q'
  · rintro ⟨σ, hσ, hQ⟩
    have hQ' : σ • Q.asIdeal = Q'.asIdeal := by
      simpa only [PrimeSpectrum.asIdeal_smul] using congrArg PrimeSpectrum.asIdeal hQ
    apply AlgHom.ext
    intro a
    have h := normalizationResidueConstantMap_smul k A κ Ω Q.asIdeal F Q'.asIdeal σ hQ' a
    rw [hσ] at h
    exact h.symm

end EtaleFundamentalGroups.Inertia
