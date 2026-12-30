/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSourceArithmetic

/-!
# Matching original decomposition lifts in the first quotient

Equality of the actual decomposition images matches a lift of every
automorphism fixing the constants selected by the first prime. The
arithmetic projection proves that the second actual lift has the same
literal constant restriction. This common step is independent of which
finite cover is used to detect the residue point.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale SchemeTheory ProCGroups.Abelian

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] Ideal.Quotient.field normalizationCommAlgGaloisAction

variable (k R F κ Ω : Type u) [Field k] [Finite k]
  [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F] [Field κ] [Field Ω]
  [Algebra k R] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra R F] [IsFractionRing R F] [Algebra R Ω] [Algebra F Ω] [Algebra κ Ω]
  [IsScalarTower k R Ω] [IsScalarTower k F Ω] [IsScalarTower R F Ω]
  [IsScalarTower k κ Ω] [Algebra.FiniteType k R] [Algebra.IsAlgebraic k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  [IsGalois F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  (Q Q' : Ideal (normalizationCommAlgCat R Ω)) [Q.IsMaximal] [Q'.IsMaximal]

omit [IsDomain R] [Q'.IsMaximal] in
/-- Matching is valid in the first quotient of any original pointed
scheme source. Its arithmetic projection retains the literal restriction
to the supplied constant closure. -/
theorem exists_matching_pointed_firstDecomposition_lifts
    {U : Scheme.{u}} [IsIntegral U] (c : U ⟶ Spec (.of k))
    (j : Spec (.of F) ⟶ U) (xi : Spec (.of Ω) ⟶ U)
    (hxi : ξ F Ω ≫ j = xi) (hbase : xi ≫ c = ξ k Ω)
    (σ : Gal(κ/k)) (hσ : σ ∈ (normalizationResidueConstantField k R κ Ω Q).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ c xi
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (pointedFieldSourceHom j xi hxi)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) :
    ∃ (d : normalizationDecompositionGroup R F Ω Q)
      (e : normalizationDecompositionGroup R F Ω Q'),
      (d.val.restrictScalars k).restrictNormal κ = σ ∧
      (e.val.restrictScalars k).restrictNormal κ = σ ∧
      arithmeticFirstMk
          (arithmeticFundamentalGroupHom k κ c xi).toMonoidHom.ker
          (pointedFieldSourceHom j xi hxi d.val) =
        arithmeticFirstMk
          (arithmeticFundamentalGroupHom k κ c xi).toMonoidHom.ker
          (pointedFieldSourceHom j xi hxi e.val) := by
  let π := arithmeticFundamentalGroupHom k κ c xi
  let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (pointedFieldSourceHom j xi hxi)
  obtain ⟨d, hd⟩ := exists_normalizationDecomposition_lift_selected_constants k R F κ Ω Q σ hσ
  have hmem : q d.val ∈
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range := by
    rw [← hD]
    exact ⟨d, rfl⟩
  obtain ⟨e, heq⟩ := hmem
  have heq' : arithmeticFirstMk π.toMonoidHom.ker (pointedFieldSourceHom j xi hxi e.val) =
      arithmeticFirstMk π.toMonoidHom.ker (pointedFieldSourceHom j xi hxi d.val) := heq
  have hlabel := congrArg (arithmeticFirstProjection π) heq'
  rw [arithmeticFirstProjection_apply_mk, arithmeticFirstProjection_apply_mk] at hlabel
  have he : (e.val.restrictScalars k).restrictNormal κ = σ :=
    (pointedFieldSource_arithmetic_restriction k F κ Ω c j xi hxi hbase e.val).symm.trans
      (hlabel.trans ((pointedFieldSource_arithmetic_restriction
        k F κ Ω c j xi hxi hbase d.val).trans hd))
  exact ⟨d, e, hd, he, heq'.symm⟩

omit [Q'.IsMaximal] in
/-- The same actual decomposition images supply matching original lifts of
any permitted constant automorphism, with both constant labels proved. -/
theorem exists_matching_firstDecomposition_lifts
    (σ : Gal(κ/k)) (hσ : σ ∈ (normalizationResidueConstantField k R κ Ω Q).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ
        (Spec.algebraMap k R) (Spec.algebraMap R Ω)
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom R F Ω)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) :
    ∃ (d : normalizationDecompositionGroup R F Ω Q)
      (e : normalizationDecompositionGroup R F Ω Q'),
      (d.val.restrictScalars k).restrictNormal κ = σ ∧
      (e.val.restrictScalars k).restrictNormal κ = σ ∧
      arithmeticFirstMk
          (arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R)
            (Spec.algebraMap R Ω)).toMonoidHom.ker
          (affineFieldSourceHom R F Ω d.val) =
        arithmeticFirstMk
          (arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R)
            (Spec.algebraMap R Ω)).toMonoidHom.ker
          (affineFieldSourceHom R F Ω e.val) := by
  have hbase : Spec.algebraMap R Ω ≫ Spec.algebraMap k R = ξ k Ω :=
    ((Spec.homEquivAlgHom (R := k) (A := R) (B := Ω)).symm
      (IsScalarTower.toAlgHom k R Ω)).property
  exact exists_matching_pointed_firstDecomposition_lifts k R F κ Ω Q Q'
    (Spec.algebraMap k R) (Spec.algebraMap R F) (Spec.algebraMap R Ω)
    (affineFieldSource_comp R F Ω) hbase σ hσ hD

end EtaleFundamentalGroups.Inertia
