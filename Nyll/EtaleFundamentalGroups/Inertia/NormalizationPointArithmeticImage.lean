/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverArithmeticLifts
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The actual arithmetic image at a closed first-cover point

An actual closed normalization point selects a finite residue field in a
constant closure. The native affine decomposition calculation identifies
its first-cover stabilizer's arithmetic image with that finite field's
open fixing subgroup. The openness statement needs no separately supplied
arithmetic subgroup or rationality assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open TopologicalSpace SchemeTheory ProCGroups.Abelian EtaleFundamentalGroups NeronModelInfra

namespace EtaleFundamentalGroups.Inertia

universe u

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsAlgClosed κ] [IsSepClosed κ] [IsSepClosure k κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

omit [IsSepClosed κ] in
/-- The original first-cover stabilizer at a closed normalization point
has open arithmetic image, proved using its actual finite residue field. -/
theorem firstCoverNormalizationPoint_arithmeticImage_isOpen
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hclosed : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z}) :
    IsOpen (((MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
      (firstCoverNormalizationPointMk j Ω π z)).map
        (arithmeticFirstProjection π).toMonoidHom : Subgroup Gal(κ/k)) : Set Gal(κ/k)) := by
  let F := U.functionField
  let : Algebra k F := stalkAlgebra (j ≫ c) (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let α : κ →ₐ[k] Ω := IsSepClosed.lift (K := k) (L := κ) (M := Ω)
  let : Algebra κ Ω := α.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := IsScalarTower.of_algebraMap_eq fun x => (α.commutes x).symm
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have hbase : U.fromSpecStalk (genericPoint U) ≫ (j ≫ c) = Spec.algebraMap k F :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (j ≫ c) (genericPoint U)
  have hΩbase : U.genericExtensionMorphism Ω ≫ (j ≫ c) = Spec.algebraMap k Ω := by
    change (Spec.algebraMap F Ω ≫ U.fromSpecStalk (genericPoint U)) ≫ (j ≫ c) = _
    rw [Category.assoc, hbase, ← Spec.map_comp]
    rfl
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (U := ⊤)
    (x := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z) (by trivial)
  let : Nonempty V := ⟨⟨(U.genericExtensionMorphism Ω ≫ j).fromNormalization z, hzV⟩⟩
  let A := Γ(X, V)
  let : Algebra A F := j.functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing A F := j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
  have : IsIntegrallyClosed A := IsNormalIntegral.affine_isIntegrallyClosed V hV
  let : Algebra X.functionField Ω :=
    ((algebraMap F Ω).comp j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let := X.affineExtensionAlgebra V Ω
  have : IsScalarTower A F Ω := j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  obtain ⟨Q, hQ, -, hQmax⟩ :=
    exists_openGenericNormalizationChart_maximalPoint j Ω V hV z hzV hclosed
  have : Q.asIdeal.IsMaximal := hQmax
  let cA := hV.fromSpec ≫ c
  let : Algebra k A := (Spec.homEquiv cA).hom.toAlgebra
  have hcA : Spec.algebraMap k A = cA := Spec.homEquiv.symm_apply_apply cA
  have hfinite : (algebraMap k A).FiniteType := by
    have : LocallyOfFiniteType (Spec.algebraMap k A) := by
      rw [hcA]
      infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  have : Algebra.FiniteType k A := (RingHom.finiteType_algebraMap).mp hfinite
  have : IsScalarTower k A Ω := by
    apply IsScalarTower.of_algebraMap_eq'
    have he : CommRingCat.ofHom (algebraMap k Ω) =
        CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom (algebraMap A Ω) := by
      apply Spec.map_injective
      have hgeneric : Spec.algebraMap A Ω ≫ hV.fromSpec =
          U.genericExtensionMorphism Ω ≫ j :=
        spec_algebraMap_openGenericNormalizationChart_fromSpec j Ω V hV
      have hsquare : Spec.algebraMap k Ω = Spec.algebraMap A Ω ≫ Spec.algebraMap k A :=
        hΩbase.symm.trans
          ((congrArg (· ≫ c) hgeneric.symm).trans
            ((Category.assoc _ _ _).trans (congrArg (Spec.algebraMap A Ω ≫ ·) hcA.symm)))
      exact hsquare.trans (Spec.map_comp _ _).symm
    exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of Ω => f.hom) he
  have : (show Ideal (normalizationCommAlgCat A Ω) from Q.asIdeal).IsMaximal := hQmax
  have hD : (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
        (firstCoverNormalizationPointMk j Ω π z)).map
          (arithmeticFirstProjection π).toMonoidHom =
      (normalizationResidueConstantOpenSubgroup k A κ Ω Q.asIdeal).toSubgroup := by
    have hz := congrArg
      (fun z' : (U.genericExtensionMorphism Ω ≫ j).normalization =>
        (MulAction.stabilizer (ArithmeticFirstQuotient (π).toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z')).map
            (arithmeticFirstProjection π).toMonoidHom) hQ.symm
    have hchart := congrArg
      (fun S : Subgroup (ArithmeticFirstQuotient (π).toMonoidHom.ker) =>
        S.map (arithmeticFirstProjection π).toMonoidHom)
      (firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q)
    exact hz.trans (hchart.trans (firstNormalizationDecomposition_arithmetic_range
      k A F κ Ω Q.asIdeal (j ≫ c) (U.fromSpecStalk (genericPoint U)) hΩbase))
  rw [hD]
  exact (normalizationResidueConstantOpenSubgroup k A κ Ω Q.asIdeal).isOpen

end EtaleFundamentalGroups.Inertia
