/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueConstantDecomposition
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.ArithmeticRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.RationalCuspArithmeticNormalizer
public import Mathlib.FieldTheory.KrullTopology

/-!
# Native arithmetic lifts at the same first-cover normalization point

The original field-source arithmetic label is literal restriction over a
finite base. The first quotient keeps that label. Consequently the original
decomposition image maps onto exactly the fixing subgroup of the constant
field selected by the same normalization prime. Restricting the original
first quotient to this actual open subgroup gives arithmetic surjectivity
of the same decomposition image without an arithmetic-lifting premise.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale SchemeTheory
open ProCGroups.Abelian AnabelianGeometry.FiniteField.ArithmeticSection

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Over a finite base the proved inner correction in the original generic
arithmetic label is trivial, so its full constant label is literal restriction. -/
theorem fieldSource_arithmetic_restriction_of_finite_base
    (k F κ Ω : Type u) [Field k] [Finite k] [Field F] [Field κ] [Field Ω]
    [Algebra k F] [Algebra k κ] [Algebra k Ω]
    [Algebra F Ω] [Algebra κ Ω]
    [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
    [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
    (hbase : (ξ F Ω ≫ j) ≫ c = ξ k Ω) (γ : Gal(Ω/F)) :
    arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)
        (fieldSourceAbsoluteGaloisHom F Ω j γ) =
      (γ.restrictScalars k).restrictNormal κ := by
  obtain ⟨α, hα⟩ := exists_fieldSource_arithmetic_restriction_label k F κ Ω c j hbase
  exact (hα γ).trans (GaloisCohomology.galois_conjugation_eq_of_finite_base k κ _ _)

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Inertia

universe u

section SelectedConstants

variable (k A κ Ω : Type u)
  [Field k] [CommRing A] [Field κ] [Field Ω]
  [Algebra k A] [Algebra.FiniteType k A] [Algebra k κ] [Algebra k Ω]
  [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower k A Ω] [IsScalarTower k κ Ω]
  [Algebra.IsAlgebraic k κ] [IsAlgClosed κ]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]

/-- The original closed normalization point supplies its actual open
constant fixing subgroup through its finite residue-field embedding. -/
def normalizationResidueConstantOpenSubgroup : OpenSubgroup Gal(κ/k) := by
  let E := normalizationResidueConstantField k A κ Ω Q
  have : FiniteDimensional k E :=
    normalizationResidueConstantField_finiteDimensional k A κ Ω Q
  exact ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩

end SelectedConstants

variable (k A F κ Ω : Type u)
  [Field k] [Finite k] [CommRing A] [IsIntegrallyClosed A]
  [Field F] [Field κ] [Field Ω]
  [Algebra k A] [Algebra.FiniteType k A] [Algebra k F]
  [Algebra k κ] [Algebra k Ω] [Algebra A F] [IsFractionRing A F]
  [Algebra F Ω] [Algebra A Ω] [Algebra κ Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω]
  [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsGalois F Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
  [IsSepClosure k κ] [IsSepClosure F Ω] [IsSepClosed Ω]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of k)) (j : Spec (.of F) ⟶ X)
  (hbase : (ξ F Ω ≫ j) ≫ c = ξ k Ω)

include hbase in
/-- The original first-quotient decomposition image has exactly the
arithmetic image selected by the same original normalization prime. -/
theorem firstNormalizationDecomposition_arithmetic_range :
    let π := arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)
    let q := ((arithmeticFirstMk π.toMonoidHom.ker).comp
      (fieldSourceAbsoluteGaloisHom F Ω j)).toMonoidHom.comp
        (normalizationDecompositionInclusion A F Ω Q)
    q.range.map (arithmeticFirstProjection π).toMonoidHom =
      (normalizationResidueConstantOpenSubgroup k A κ Ω Q).toSubgroup := by
  intro π q
  change q.range.map (arithmeticFirstProjection π).toMonoidHom =
    (normalizationResidueConstantField k A κ Ω Q).fixingSubgroup
  ext σ
  constructor
  · rintro ⟨x, ⟨d, rfl⟩, rfl⟩
    change arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)
      (fieldSourceAbsoluteGaloisHom F Ω j d.val) ∈ _
    rw [fieldSource_arithmetic_restriction_of_finite_base k F κ Ω c j hbase]
    exact normalizationDecomposition_restrict_constants_mem_fixingSubgroup k A F κ Ω Q d
  · intro hσ
    obtain ⟨d, hd⟩ := exists_normalizationDecomposition_lift_selected_constants
      k A F κ Ω Q σ hσ
    refine ⟨q d, ⟨d, rfl⟩, ?_⟩
    change arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)
      (fieldSourceAbsoluteGaloisHom F Ω j d.val) = σ
    exact (fieldSource_arithmetic_restriction_of_finite_base
      k F κ Ω c j hbase d.val).trans hd

include hbase in
/-- After restriction to the exact constants of the same prime, the
original first-quotient decomposition subgroup surjects onto the actual
restricted arithmetic group. Its elements retain their original first
quotient representatives. -/
theorem firstNormalizationDecomposition_restrictedArithmetic_surjective :
    let π := arithmeticFundamentalGroupHom k κ c (ξ F Ω ≫ j)
    let q := ((arithmeticFirstMk π.toMonoidHom.ker).comp
      (fieldSourceAbsoluteGaloisHom F Ω j)).toMonoidHom.comp
        (normalizationDecompositionInclusion A F Ω Q)
    let G := normalizationResidueConstantOpenSubgroup k A κ Ω Q
    let H := arithmeticPreimage (arithmeticFirstProjection π) G
    Function.Surjective
      ((restrictedArithmetic (arithmeticFirstProjection π) G).toMonoidHom.comp
        (q.range.subgroupOf H.toSubgroup).subtype) := by
  intro π q G H σ
  have hrange : q.range.map (arithmeticFirstProjection π).toMonoidHom = G.toSubgroup :=
    firstNormalizationDecomposition_arithmetic_range k A F κ Ω Q c j hbase
  have hσ : (σ : Gal(κ/k)) ∈ q.range.map (arithmeticFirstProjection π).toMonoidHom := by
    rw [hrange]
    exact σ.property
  obtain ⟨x, hx, hlabel⟩ := hσ
  change arithmeticFirstProjection π x = (σ : Gal(κ/k)) at hlabel
  have hxH : x ∈ H := by
    change arithmeticFirstProjection π x ∈ G
    rw [hlabel]
    exact σ.property
  refine ⟨⟨⟨x, hxH⟩, hx⟩, ?_⟩
  apply Subtype.ext
  exact hlabel

end EtaleFundamentalGroups.Inertia
