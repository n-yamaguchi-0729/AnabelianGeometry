module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FieldChartInertiaParameter
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisPointedSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedBaseIsomorphism

/-! # The parameter at the same native prime under a pointed model isomorphism -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower

local instance pointedFieldIso_constantAmbientTower
    {k F Ω : Type} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    (v : Place k F) : IsScalarTower k v.toValuationSubring Ω :=
  IsScalarTower.of_algebraMap_eq (IsScalarTower.algebraMap_apply k F Ω)

/-- The pointed model isomorphism evaluates the same absolute representative
through its inverse on the native function fields. -/
theorem pointedSchemeIso_apply_absoluteGeneric_of_restrict
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (J : X ≅ Y) (Ω : Type) [Field Ω] [IsSepClosed Ω]
    [Algebra X.functionField Y.functionField]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    [IsScalarTower X.functionField Y.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosure Y.functionField Ω]
    (hxy : X.genericExtensionMorphism Ω ≫ J.hom = Y.genericExtensionMorphism Ω)
    (σ : Gal(Ω/Y.functionField)) :
    pointedFundamentalGroupHom J.hom (X.genericExtensionMorphism Ω)
        (Y.genericExtensionMorphism Ω) hxy
        (absoluteGenericGaloisToFundamentalGroup X Ω (σ.restrictScalars X.functionField)) =
      absoluteGenericGaloisToFundamentalGroup Y Ω σ := by
  let x := X.genericExtensionMorphism Ω
  let y := Y.genericExtensionMorphism Ω
  let E := namedModelPointedGroupEquiv J x y hxy
  have hback : y ≫ J.inv = x := by
    change Y.genericExtensionMorphism Ω ≫ J.inv = X.genericExtensionMorphism Ω
    rw [← hxy, Category.assoc, J.hom_inv_id, Category.comp_id]
  have hσ : E.symm (absoluteGenericGaloisToFundamentalGroup Y Ω σ) =
      absoluteGenericGaloisToFundamentalGroup X Ω (σ.restrictScalars X.functionField) :=
    absoluteGenericGaloisToFundamentalGroup_pointed_naturality J.inv Ω hback σ
  exact (congrArg E hσ).symm.trans (E.apply_symm_apply _)

/-- The same actual normalized inertia element at the localized cover prime
gives the original boundary parameter in the literal model after chart transport. -/
theorem exists_pointedSchemeIso_placeInertia_parameter
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y] (J : X ≅ Y)
    [Algebra k X.functionField] [Algebra k Y.functionField]
    [Algebra X.functionField Y.functionField]
    (e : X.functionField ≃ₐ[k] Y.functionField)
    (he : ∀ z, e z = algebraMap X.functionField Y.functionField z)
    (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra k Ω]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω]
    [IsScalarTower X.functionField Y.functionField Ω]
    [IsScalarTower k X.functionField Ω] [IsScalarTower k Y.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosure Y.functionField Ω]
    (hxy : X.genericExtensionMorphism Ω ≫ J.hom = Y.genericExtensionMorphism Ω)
    (p : Place k X.functionField)
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal] :
    let w := Place.congrRingEquiv e.toRingEquiv e.commutes p
    let m := pointedFundamentalGroupHom J.hom (X.genericExtensionMorphism Ω)
      (Y.genericExtensionMorphism Ω) hxy
    ∃ (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)) (hR : R.IsMaximal),
      let : R.IsMaximal := hR
      ∀ b : (primeToRootsSystem k k).inverseLimit,
        m (absoluteGenericGaloisToFundamentalGroup X Ω
          (actualNormalizationInertiaElement p.toValuationSubring X.functionField Ω Q
            (placeInertiaConstantRootsEquiv k X.functionField Ω p Q b))) =
        absoluteGenericGaloisToFundamentalGroup Y Ω
          (actualNormalizationInertiaElement w.toValuationSubring Y.functionField Ω R
            (placeInertiaConstantRootsEquiv k Y.functionField Ω w R b)) := by
  intro w m
  obtain ⟨R, hR, hr⟩ := exists_fieldChart_normalizationPrime_same_parameter
    k X.functionField Y.functionField Ω e he p Q
  refine ⟨R, hR, ?_⟩
  intro _ b
  let σ := actualNormalizationInertiaElement w.toValuationSubring Y.functionField Ω R
    (placeInertiaConstantRootsEquiv k Y.functionField Ω w R b)
  exact (congrArg (fun a => m (absoluteGenericGaloisToFundamentalGroup X Ω a)) (hr b).symm).trans
    (pointedSchemeIso_apply_absoluteGeneric_of_restrict J Ω hxy σ)

end AnabelianGeometry.WeightFiltration
