/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverStalkDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorStalkInertia
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationDecompositionClosed
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceStalk
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension

/-!
# The original interior first-cover decomposition has no geometric kernel

Every actual first-cover stabilizer is a compact image of its native
normalization-prime decomposition group. At a closed interior point, the
same affine prime localizes to the literal stalk with its full inertia
unchanged. Strict-local triviality kills that inertia in the original
fundamental group. The arbitrary-closed-point residue sequence then gives
the exact zero intersection with the original first arithmetic kernel,
including for nonrational closed points and including wild inertia.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups SchemeTheory TopologicalSpace
open ProCGroups.Abelian NeronModelInfra

namespace EtaleFundamentalGroups.Inertia

universe u v

attribute [local instance] normalizationCommAlgGaloisAction

private local instance integralOpenDominant
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

/-- The stabilizer of the actual first-cover point is compact, using its
original affine-chart decomposition image. -/
theorem firstCoverNormalizationPoint_decomposition_isCompact
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)
    (x : FirstCoverNormalizationPoint j Ω π) :
    IsCompact (MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x :
      Set (ArithmeticFirstQuotient π.toMonoidHom.ker)) := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (U := ⊤)
    (x := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z) (by trivial)
  let : Nonempty V := ⟨⟨(U.genericExtensionMorphism Ω ≫ j).fromNormalization z, hzV⟩⟩
  let : Algebra Γ(X, V) U.functionField := j.functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing Γ(X, V) U.functionField :=
    j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
  let : Algebra X.functionField Ω :=
    ((algebraMap U.functionField Ω).comp
      j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let := X.affineExtensionAlgebra V Ω
  have : IsScalarTower Γ(X, V) U.functionField Ω :=
    j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  obtain ⟨Q, hQ, -⟩ := exists_openGenericNormalizationChart_point j Ω V hV z hzV
  have hchart := firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV
    (show PrimeSpectrum (normalizationCommAlgCat Γ(X, V) Ω) from Q)
  have hpoint := congrArg
    (fun z' : (U.genericExtensionMorphism Ω ≫ j).normalization =>
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z')) hQ
  exact (congrArg
    (fun D : Subgroup (ArithmeticFirstQuotient π.toMonoidHom.ker) =>
      IsCompact (D : Set (ArithmeticFirstQuotient π.toMonoidHom.ker)))
    (hpoint.symm.trans hchart)).mpr
      (normalizationDecompositionImage_isCompact Γ(X, V) U.functionField Ω Q.asIdeal
        ((arithmeticFirstMk π.toMonoidHom.ker).comp
          (fieldSourceAbsoluteGaloisHom U.functionField Ω (U.fromSpecStalk (genericPoint U)))))

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsAlgClosed κ] [IsSepClosure k κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

omit [IsNormalIntegral X] in
/-- Full original inertia vanishes at every closed interior first-cover
point. Rationality of the original base point is not an assumption. -/
theorem firstCoverInteriorPoint_decomposition_inf_ker_eq_bot
    (x : FirstCoverNormalizationPoint j Ω π)
    (hclosed : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X))
    (hopen : firstCoverNormalizationBase j Ω π x ∈ Set.range j) :
    MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker) x ⊓
        (arithmeticFirstProjection π).toMonoidHom.ker = ⊥ := by
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  change IsClosed ({(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} : Set X) at hclosed
  change (U.genericExtensionMorphism Ω ≫ j).fromNormalization z ∈ Set.range j at hopen
  obtain ⟨u, hu⟩ := hopen
  let F := U.functionField
  let g := U.fromSpecStalk (genericPoint U)
  have : IsDominant g := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
  let A := U.presheaf.stalk u
  let : Algebra A F := genericFieldSourceStalkAlgebra g u
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing g u
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have hlocal := firstCoverNormalizationPoint_exists_stalkPrime_decomposition_inertia
    k κ Ω c j (𝟙 U)
  have huclosed : IsClosed ({j u} : Set X) := hu.symm ▸ hclosed
  obtain ⟨Qraw, hQ, -, hI⟩ := hlocal z u hu.symm huclosed
  let Q : Ideal (normalizationCommAlgCat A Ω) := Qraw
  have hQmax : Q.IsMaximal := hQ
  have hbot := genericFieldSourceStalk_inertia_image_eq_bot F Ω g u
  let q₀ := fieldSourceAbsoluteGaloisHom F Ω g
  have hI' :
      MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) ⊓
          (arithmeticFirstProjection π).toMonoidHom.ker =
        (Q.inertia Gal(Ω/F)).map
          ((arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom.comp q₀.toMonoidHom) := hI
  apply hI'.trans
  exact (Subgroup.map_map (Q.inertia Gal(Ω/F))
    (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom q₀.toMonoidHom).symm.trans
      ((congrArg
        (fun H : Subgroup π₁ᵉᵗ(U.genericExtensionMorphism Ω) =>
          H.map (arithmeticFirstMk (π).toMonoidHom.ker).toMonoidHom)
        (@hbot Q hQmax)).trans
          (Subgroup.map_bot _))

end EtaleFundamentalGroups.Inertia
