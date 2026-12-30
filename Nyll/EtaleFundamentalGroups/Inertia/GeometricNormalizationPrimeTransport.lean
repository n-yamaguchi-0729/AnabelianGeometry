module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeInertiaConjugacy
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison

/-! # A geometric conjugator at the same arithmetic cover cusp -/

public section

noncomputable section

open AlgebraicCurve SchemeTheory
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

universe u

local instance geometricNormalizationPrimeAction
    {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (v : Place k F)
    [Algebra v.toValuationSubring Ω] [IsScalarTower v.toValuationSubring F Ω] :
    MulSemiringAction Gal(Ω/F) (integralClosure v.toValuationSubring Ω) :=
  IsIntegralClosure.MulSemiringAction v.toValuationSubring F Ω _

attribute [local instance] normalizationCommAlgGaloisAction

/-- The native normalization action and its fraction-field presentation
translate the same underlying ideal. -/
theorem nativeNormalizationPrime_smul_eq_fractionField_smul
    {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [IsSepClosure F Ω]
    (v : Place k F) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω]
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) (σ : Gal(Ω/F)) :
    (show Ideal (integralClosure v.toValuationSubring Ω) from σ • Q) =
      σ • (show Ideal (integralClosure v.toValuationSubring Ω) from Q) := by
  let R : Ideal (integralClosure v.toValuationSubring Ω) := Q
  ext z
  let zn : normalizationCommAlgCat v.toValuationSubring Ω := z
  change zn ∈ σ • Q ↔ z ∈ σ • R
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hz := normalizationCommAlg_smul_eq_galRestrict σ⁻¹ zn
  change (show integralClosure v.toValuationSubring Ω from σ⁻¹ • zn) = σ⁻¹ • z at hz
  have hr := Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := σ) (S := R) (x := z)
  exact (Iff.of_eq (congrArg (fun a => a ∈ R) hz)).trans hr.symm

/-- The same prime orbit theorem for the original native normalization action. -/
theorem exists_smul_nativeNormalizationPrime_eq
    {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [IsSepClosure F Ω]
    (v : Place k F) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω]
    (Q Q' : Ideal (normalizationCommAlgCat v.toValuationSubring Ω))
    [hQ : Q.IsMaximal] [hQ' : Q'.IsMaximal] :
    ∃ σ : Gal(Ω/F), σ • Q = Q' := by
  let R : Ideal (integralClosure v.toValuationSubring Ω) := Q
  let R' : Ideal (integralClosure v.toValuationSubring Ω) := Q'
  let : R.IsMaximal := hQ
  let : R'.IsMaximal := hQ'
  obtain ⟨σ, hσ⟩ := exists_smul_absoluteNormalizationPrime_eq v R R'
  exact ⟨σ, (nativeNormalizationPrime_smul_eq_fractionField_smul v Q σ).trans hσ⟩

/-- A prime translate can be chosen in the geometric kernel if the original
stabilizer supplies all arithmetic labels. The very same translate compares
both peripheral subgroup images. -/
theorem peripheralImages_geometric_conjugate_of_translate
    {M R G Γ : Type*} [Group M] [Ring R] [MulSemiringAction M R] [Group G] [Group Γ]
    (Q Q' : Ideal R) (q : M →* G) (π : G →* Γ)
    (hQ : Function.Surjective ((π.comp q).comp (MulAction.stabilizer M Q).subtype))
    (hmove : ∃ g : M, g • Q = Q') :
    ∃ σ : M, σ • Q = Q' ∧ π (q σ) = 1 ∧
      (Q'.inertia M).map q = ((Q.inertia M).map q).map (MulAut.conj (q σ)).toMonoidHom ∧
      (MulAction.stabilizer M Q').map q =
        ((MulAction.stabilizer M Q).map q).map (MulAut.conj (q σ)).toMonoidHom := by
  obtain ⟨g, hg⟩ := hmove
  obtain ⟨d, hd⟩ := hQ (π (q g))⁻¹
  let σ := g * d.val
  have hfix : d.val • Q = Q := d.property
  have hσ : σ • Q = Q' := (mul_smul g d.val Q).trans ((congrArg (g • ·) hfix).trans hg)
  have hlabel : π (q σ) = 1 := by
    change (π.comp q) (g * d.val) = 1
    rw [map_mul]
    exact (congrArg (fun x => π (q g) * x) hd).trans (mul_inv_cancel _)
  refine ⟨σ, hσ, hlabel, ?_, ?_⟩
  · rw [← hσ]
    exact inertia_smul_map Q σ q
  · rw [← hσ, MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, Subgroup.map_map]
    apply congrArg (fun f => (MulAction.stabilizer M Q).map f)
    apply MonoidHom.ext
    intro x
    change q (σ * x * σ⁻¹) = q σ * q x * (q σ)⁻¹
    simp only [map_mul, map_inv]

/-- The geometric conjugacy is constructed in the original valuation-ring
normalization, with its fraction-field action on both original primes. -/
theorem normalizationPeripheralImages_geometric_conjugate
    {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [IsSepClosure F Ω]
    (v : Place k F) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω]
    (Q Q' : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal] [Q'.IsMaximal]
    {G Γ : Type*} [Group G] [Group Γ] (q : Gal(Ω/F) →* G) (π : G →* Γ)
    (hQ : Function.Surjective ((π.comp q).comp (MulAction.stabilizer Gal(Ω/F) Q).subtype)) :
    ∃ σ : Gal(Ω/F), σ • Q = Q' ∧ π (q σ) = 1 ∧
      (Q'.inertia Gal(Ω/F)).map q =
        ((Q.inertia Gal(Ω/F)).map q).map (MulAut.conj (q σ)).toMonoidHom ∧
      (MulAction.stabilizer Gal(Ω/F) Q').map q =
        ((MulAction.stabilizer Gal(Ω/F) Q).map q).map (MulAut.conj (q σ)).toMonoidHom :=
  peripheralImages_geometric_conjugate_of_translate Q Q' q π hQ
    (exists_smul_absoluteNormalizationPrime_eq v Q Q')

end EtaleFundamentalGroups.Inertia
