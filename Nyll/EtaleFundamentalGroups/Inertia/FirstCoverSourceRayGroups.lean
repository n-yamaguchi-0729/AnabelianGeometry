/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.EtaleFundamentalGroups.Inertia.StalkPlaceArtinImage
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.OriginalRayLocalImages
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-!
# Original first-cover groups at the actual source-field place

A closed first-cover point selects its actual compactification point and
therefore its actual place in the original open function field. The same
normalization prime is carried from an affine chart through the literal
stalk to that place's valuation ring. Both full decomposition and full
inertia survive these coefficient identifications in the original
absolute Galois group. Their images use the original generic-source map
and the original first quotient throughout.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory TopologicalSpace ProCGroups.Abelian
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

open EtaleFundamentalGroups.Tame

attribute [local instance]
  normalizationCommAlgGaloisAction
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  FunctionField.placeAmbientAlgebra
  FunctionField.placeAmbientTower

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

attribute [local instance] AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

variable (k κ : Type u) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

/-- One maximal prime at the original point's actual source-field place
recovers both its full first-cover decomposition and its full geometric
inertia image. No comparison of replacement local groups is supplied. -/
theorem firstCoverNormalizationPoint_exists_placeSourceGroups
    (x : FirstCoverNormalizationPoint j Ω π)
    (hclosed : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X)) :
    let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let v := openSourcePlaceEquiv c j
      ⟨firstCoverNormalizationBase j Ω π x, mem_closedPoints_iff.mpr hclosed⟩
    ∃ Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω), Q.IsMaximal ∧
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x =
        (placeFieldSourceDecompositionHom p v Q).range.map
          (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom ∧
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x ⊓
          (arithmeticFirstProjection π).toMonoidHom.ker =
        (placeFieldSourceInertiaHom p v Q).toMonoidHom.range.map
          (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom := by
  intro baseAlgebra
  obtain ⟨z, rfl⟩ : ∃ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
      firstCoverNormalizationPointMk j Ω π z = x := Quotient.exists_rep x
  intro v
  change IsClosed ({(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} : Set X) at hclosed
  let a := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z
  let A := X.presheaf.stalk a
  let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) a
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) a
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hlocal := firstCoverNormalizationPoint_exists_stalkPrime_decomposition_inertia
    k κ Ω c (𝟙 X) j
  obtain ⟨Qs, hQs, hDsRaw, hIsRaw⟩ := hlocal z a rfl hclosed
  have hDs :
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) =
        (((arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom.comp
          (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom).comp
          (normalizationDecompositionInclusion A F Ω Qs)).range := hDsRaw
  have hIs :
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) ⊓
          (arithmeticFirstProjection π).toMonoidHom.ker =
        (Qs.inertia Gal(Ω/F)).map
          ((arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom.comp
            (fieldSourceAbsoluteGaloisHom F Ω p).toMonoidHom) := hIsRaw
  have hv : (algebraMap A F).range = v.toValuationSubring.toSubring :=
    closedPointSourcePlace_range c (p ≫ j)
      ((Category.assoc p j c).trans (fromSpecStalk_genericPoint_comp_base (j ≫ c)))
      ⟨a, mem_closedPoints_iff.mpr hclosed⟩
  have hplacePrime :=
    exists_placeNormalizationPrime_decomposition_inertia_eq_of_range A Ω v hv
  obtain ⟨Qraw, hQraw, hDraw, hIraw⟩ := @hplacePrime Qs hQs
  let Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω) := Qraw
  have hQ : Q.IsMaximal := hQraw
  have hD : MulAction.stabilizer Gal(Ω/F) Qs = MulAction.stabilizer Gal(Ω/F) Q :=
    (normalizationCommAlg_stabilizer_eq_fractionFieldStabilizer
      (A := A) («F» := F) («Ω» := Ω) Qs).trans
      (hDraw.trans
        (normalizationCommAlg_stabilizer_eq_fractionFieldStabilizer
          (A := v.toValuationSubring) («F» := F) («Ω» := Ω) Q).symm)
  have hI : Qs.inertia Gal(Ω/F) = Q.inertia Gal(Ω/F) :=
    (normalizationCommAlg_inertia_eq_fractionFieldInertia
      (A := A) («F» := F) («Ω» := Ω) Qs).trans
      (hIraw.trans
        (normalizationCommAlg_inertia_eq_fractionFieldInertia
          (A := v.toValuationSubring) («F» := F) («Ω» := Ω) Q).symm)
  refine ⟨Q, hQ, ?_, ?_⟩
  · rw [hDs]
    apply Subgroup.ext
    intro γ
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨fieldSourceAbsoluteGaloisHom F Ω p d.val,
        ⟨⟨d.val, hD ▸ d.property⟩, rfl⟩, rfl⟩
    · rintro ⟨γ, ⟨d, rfl⟩, rfl⟩
      exact ⟨⟨d.val, hD.symm ▸ d.property⟩, rfl⟩
  · rw [hIs, hI]
    apply Subgroup.ext
    intro γ
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨fieldSourceAbsoluteGaloisHom F Ω p σ, ⟨⟨σ, hσ⟩, rfl⟩, rfl⟩
    · rintro ⟨γ, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ.val, σ.property, rfl⟩

end EtaleFundamentalGroups.Inertia
