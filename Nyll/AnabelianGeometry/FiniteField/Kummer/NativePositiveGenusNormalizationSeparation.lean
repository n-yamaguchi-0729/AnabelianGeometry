/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeLangNormalizationEvaluation
public import Nyll.JacobianVarieties.Picard.AbelJacobi.PositiveGenusPointSeparation
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Positive-genus separation of the original geometric residues

The original Lang pullback of the constructed Abel--Jacobi morphism detects
the actual residue coefficient maps on an affine curve chart. The native
Lang comparison supplies equality of Jacobian values; the proved positive-
genus injectivity and the original chart inclusion then recover equality of
the same affine residue embeddings in the prescribed constant closure.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale NeronModelInfra SchemeTheory
open AlgebraicGeometry.SmoothProperCurve GoodReductionJacobian.RelativeGroupLaw
open JacobianVarieties.Picard.Unpointed EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

attribute [local instance] Ideal.Quotient.field normalizationCommAlgGaloisAction

variable (k : Type u) [Field k] [Fintype k] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (x : SchemeHomOver (𝟙 (Spec (.of k))) c)
  (R F κ Ω : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field F] [Field κ] [Field Ω]
  [Algebra k R] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra R F] [IsFractionRing R F] [Algebra R Ω] [Algebra F Ω] [Algebra κ Ω]
  [IsScalarTower k R Ω] [IsScalarTower k F Ω] [IsScalarTower R F Ω]
  [IsScalarTower k κ Ω] [Algebra.FiniteType k R] [Algebra.IsAlgebraic k κ]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  [IsGalois F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
  (j : Spec (.of R) ⟶ C) [Mono j] (hj : j ≫ c = Spec.algebraMap k R)
  (Q Q' : Ideal (normalizationCommAlgCat R Ω)) [Q.IsMaximal] [Q'.IsMaximal]

include x hj in
/-- For a positive-genus complete curve, equal decomposition images in the
first quotient of the original `π₁(U)` separate the same normalization
residues on a chart of the complete curve. Only the actual common generic
square is needed; the chart may contain points outside `U`. -/
theorem normalizationResidueConstantMap_eq_of_pointed_decompositionImage_eq_of_genus_pos
    {U : Scheme.{u}} [IsIntegral U] (i : U ⟶ C) (jU : Spec (.of F) ⟶ U)
    (yU : SchemeHomOver (Spec.algebraMap k Ω) (i ≫ c))
    (hyU : Spec.algebraMap F Ω ≫ jU = yU.val)
    (hgeneric : jU ≫ i = Spec.algebraMap R F ≫ j)
    (hg : 0 < geometricGenus k c)
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k R κ Ω Q).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (i ≫ c) yU.val
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp
        (pointedFieldSourceHom jU yU.val hyU)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) :
    normalizationResidueConstantMap k R κ Ω Q = normalizationResidueConstantMap k R κ Ω Q' := by
  let : (Jacobian k c).Over (Spec (.of k)) := ⟨toBase k c⟩
  let a : SchemeHomOver (Spec.algebraMap k R) (toBase k c) :=
    NeronModelInfra.schemeHomOverComp ⟨j, hj⟩ (abelJacobi c x)
  let aU : SchemeHomOver (i ≫ c) (toBase k c) :=
    NeronModelInfra.schemeHomOverComp ⟨i, rfl⟩ (abelJacobi c x)
  let y : SchemeHomOver (Spec.algebraMap k κ) (Spec.algebraMap k R) :=
    Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q)
  let y' : SchemeHomOver (Spec.algebraMap k κ) (Spec.algebraMap k R) :=
    Spec.homEquivAlgHom.symm (normalizationResidueConstantMap k R κ Ω Q')
  have hgenericA : jU ≫ aU.val = Spec.algebraMap R F ≫ a.val := by
    change jU ≫ (i ≫ (abelJacobi c x).val) =
      Spec.algebraMap R F ≫ (j ≫ (abelJacobi c x).val)
    rw [← Category.assoc, hgeneric, Category.assoc]
  have hvalue := normalizationLangValues_eq_of_pointed_decompositionImage_eq
    k (Jacobian k c) (groupLaw k c) (groupLaw_commutative k c)
    (abelianSchemePropertyBundle k c) R Ω a κ Q F
    (i ≫ c) aU jU yU hyU hgenericA Q' hFrob hD
  let p : SchemeHomOver (Spec.algebraMap k κ) c := NeronModelInfra.schemeHomOverComp y ⟨j, hj⟩
  let p' : SchemeHomOver (Spec.algebraMap k κ) c := NeronModelInfra.schemeHomOverComp y' ⟨j, hj⟩
  have hAJ : NeronModelInfra.schemeHomOverComp p (abelJacobi c x) =
      NeronModelInfra.schemeHomOverComp p' (abelJacobi c x) := by
    apply Subtype.ext
    have h := congrArg
      (fun t : (groupLaw k c).AlgPoints (groupLaw_commutative k c) κ =>
        (AlgPoints.toPoint t).val) hvalue
    change y.val ≫ (j ≫ (abelJacobi c x).val) =
      y'.val ≫ (j ≫ (abelJacobi c x).val) at h
    change (y.val ≫ j) ≫ (abelJacobi c x).val = (y'.val ≫ j) ≫ (abelJacobi c x).val
    rw [Category.assoc, Category.assoc]
    exact h
  have hp := abelJacobi_constantClosurePoint_injective_of_genus_pos c x κ hg hAJ
  apply (Spec.homEquivAlgHom (R := k) (A := R) (B := κ)).symm.injective
  apply Subtype.ext
  apply (cancel_mono j).mp
  exact congrArg Subtype.val hp

include x j hj in
/-- The former affine endpoint is the specialization to the chart itself.
The original decomposition images and residue embeddings are unchanged. -/
theorem normalizationResidueConstantMap_eq_of_decompositionImage_eq_of_genus_pos
    (hg : 0 < geometricGenus k c)
    (hFrob : FiniteField.frobeniusAlgEquivOfAlgebraic k κ ∈
      (normalizationResidueConstantField k R κ Ω Q).fixingSubgroup)
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (Spec.algebraMap k R) (Spec.algebraMap R Ω)
      let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom R F Ω)
      (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
        (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) :
    normalizationResidueConstantMap k R κ Ω Q = normalizationResidueConstantMap k R κ Ω Q' := by
  let y : SchemeHomOver (Spec.algebraMap k Ω) (j ≫ c) :=
    ⟨Spec.algebraMap R Ω, by
      rw [hj]
      exact ((Spec.homEquivAlgHom (R := k) (A := R) (B := Ω)).symm
        (IsScalarTower.toAlgHom k R Ω)).property⟩
  exact normalizationResidueConstantMap_eq_of_pointed_decompositionImage_eq_of_genus_pos
    k c x R F κ Ω j hj Q Q' j (Spec.algebraMap R F) y
    (affineFieldSource_comp R F Ω) rfl hg hFrob
    (by
      have hbase := congrArg
        (fun f : Spec (.of R) ⟶ Spec (.of k) =>
          let π := arithmeticFundamentalGroupHom k κ f (Spec.algebraMap R Ω)
          let q := (arithmeticFirstMk π.toMonoidHom.ker).comp (affineFieldSourceHom R F Ω)
          (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q)).range =
            (q.toMonoidHom.comp (normalizationDecompositionInclusion R F Ω Q')).range) hj
      exact hbase.mpr hD)

end AnabelianGeometry.FiniteField
