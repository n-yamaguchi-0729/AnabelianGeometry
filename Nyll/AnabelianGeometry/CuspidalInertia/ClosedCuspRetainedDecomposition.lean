/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspResidueConstants
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationArithmeticInertiaKernel
public import Mathlib.FieldTheory.KrullTopology

/-!
# Arithmetic decomposition at a closed cusp in a marked quotient

For the original normalization prime at a cusp, the decomposition image meets
the geometric kernel in precisely inertia. Its arithmetic projection is the
stabilizer of the actual residue embedding with the original marking's fixed
coefficient correction. These identities require an algebraic residue field
and apply to local discrete valuation rings.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale SchemeTheory
open EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.CuspidalInertia

universe u v

attribute [local instance] normalizationCommAlgGaloisAction

variable (k A F κ Ω : Type u)
  [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [Field κ] [Field Ω]
  [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  [Algebra.IsAlgebraic k (A ⧸ Q.under A)]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
  (hbase : (ξ F Ω ≫ j) ≫ c = ξ k Ω)

include hbase in
/-- Retaining the original marking keeps both the geometric intersection
and the corrected arithmetic stabilizer of the same closed cusp. -/
theorem closedCusp_arithmetic_quotient_decomposition_data
    {P : Type v} [Group P]
    (ρ : π₁ᵉᵗ(ξ F Ω ≫ j) →* P) (π : P →* Gal(κ/k))
    (hπ : π.comp ρ = (arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)).toMonoidHom) :
    let q := ρ.comp (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom
    let D := (q.comp (normalizationDecompositionInclusion A F Ω Q)).range
    let I := (Q.inertia Gal(Ω/F)).map q
    D ⊓ π.ker = I ∧ D ≤ Subgroup.normalizer I.carrier ∧
      ∃ α : Gal(κ/k),
        (∀ g : Gal(Ω/F), π (q g) = MulAut.conj α ((g.restrictScalars k).restrictNormal κ)) ∧
        ∀ σ : Gal(κ/k), MulAut.conj α σ ∈ D.map π ↔
          ∀ a : A, σ (closedCuspResidueMap k A κ Ω Q a) = closedCuspResidueMap k A κ Ω Q a := by
  intro q D I
  obtain ⟨α, hα⟩ := exists_fieldSource_arithmetic_restriction_label k F κ Ω c j hbase
  have hlabel (g : Gal(Ω/F)) : π (q g) =
      MulAut.conj α ((g.restrictScalars k).restrictNormal κ) :=
    (DFunLike.congr_fun hπ (fieldSourceAbsoluteGaloisHom F Ω j g)).trans (hα g)
  have hf := closedCusp_constantResidueMap_bijective k A κ Ω Q
  refine ⟨?_, ?_, α, hlabel, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨d, rfl⟩, hd⟩
      change π (q d.val) = 1 at hd
      have hd₀ : (d.val.restrictScalars k).restrictNormal κ = 1 :=
        (MulAut.conj α).injective ((hlabel d.val).symm.trans (hd.trans (map_one _).symm))
      exact ⟨d.val, (normalization_mem_inertia_iff_restrict_constants_eq_one_of_residue_bijective
        k A F κ Ω Q hf d).mpr hd₀, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      let d : normalizationDecompositionGroup A F Ω Q := ⟨g, Q.inertia_le_stabilizer hg⟩
      have hd₀ := (normalization_mem_inertia_iff_restrict_constants_eq_one_of_residue_bijective
        k A F κ Ω Q hf d).mp hg
      exact ⟨⟨d, rfl⟩, (hlabel g).trans ((congrArg (MulAut.conj α) hd₀).trans (map_one _))⟩
  · rintro x ⟨d, rfl⟩
    have hd : q d.val ∈ (Subgroup.normalizer (Q.inertia Gal(Ω/F)).carrier).map q :=
      ⟨d.val, rationalCusp_decomposition_mem_inertia_normalizer A F Ω Q d, rfl⟩
    exact Subgroup.le_normalizer_map q hd
  · intro σ
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, hd⟩
      have hδ : (d.val.restrictScalars k).restrictNormal κ = σ :=
        (MulAut.conj α).injective ((hlabel d.val).symm.trans hd)
      exact (closedCusp_exists_decomposition_lift_iff k A F κ Ω Q σ).mp ⟨d, hδ⟩
    · intro hσ
      obtain ⟨d, hd⟩ := (closedCusp_exists_decomposition_lift_iff k A F κ Ω Q σ).mpr hσ
      exact ⟨q d.val, ⟨d, rfl⟩, (hlabel d.val).trans (congrArg (MulAut.conj α) hd)⟩

include hbase in
/-- The original decomposition has open Galois image because the closed
cusp's embedded residue field is finite over the base field. -/
theorem closedCusp_arithmetic_quotient_decomposition_open_image
    [FiniteDimensional k (IsLocalRing.ResidueField A)]
    {P : Type v} [Group P]
    (ρ : π₁ᵉᵗ(ξ F Ω ≫ j) →* P) (π : P →* Gal(κ/k))
    (hπ : π.comp ρ = (arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)).toMonoidHom) :
    let q := ρ.comp (fieldSourceAbsoluteGaloisHom F Ω j).toMonoidHom
    let D := (q.comp (normalizationDecompositionInclusion A F Ω Q)).range
    IsOpen (D.map π : Set Gal(κ/k)) := by
  intro q D
  let f : A →ₐ[k] κ :=
    { closedCuspResidueMap k A κ Ω Q with
      commutes' := closedCuspResidueMap_base k A κ Ω Q }
  let r : IsLocalRing.ResidueField A →ₐ[k] κ :=
    Ideal.Quotient.liftₐ _ f (fun a ha =>
      RingHom.mem_ker.mp ((closedCuspResidueMap_ker k A κ Ω Q).symm ▸ ha))
  let L := r.fieldRange
  let : FiniteDimensional k L := (AlgEquiv.ofInjectiveField r).toLinearEquiv.finiteDimensional
  obtain ⟨_, _, α, _, hlabel⟩ := closedCusp_arithmetic_quotient_decomposition_data
    k A F κ Ω Q c j hbase ρ π hπ
  have hfix (σ : Gal(κ/k)) : σ ∈ L.fixingSubgroup ↔ ∀ a : A, σ (f a) = f a := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h a
      exact h (f a) ⟨IsLocalRing.residue A a, rfl⟩
    · rintro h _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact h a
  have he : (D.map π : Set Gal(κ/k)) =
      (MulAut.conj α).symm ⁻¹' (L.fixingSubgroup : Set Gal(κ/k)) := by
    ext σ
    change σ ∈ D.map π ↔ (MulAut.conj α).symm σ ∈ L.fixingSubgroup
    rw [hfix]
    have h := hlabel ((MulAut.conj α).symm σ)
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  have hcontinuous : Continuous ((MulAut.conj α).symm : Gal(κ/k) → Gal(κ/k)) := by
    have heq : ((MulAut.conj α).symm : Gal(κ/k) → Gal(κ/k)) =
        fun σ => α⁻¹ * σ * α := funext (MulAut.conj_symm_apply α)
    rw [heq]
    exact (continuous_const.mul continuous_id).mul continuous_const
  rw [he]
  exact L.fixingSubgroup_isOpen.preimage hcontinuous

end AnabelianGeometry.CuspidalInertia
