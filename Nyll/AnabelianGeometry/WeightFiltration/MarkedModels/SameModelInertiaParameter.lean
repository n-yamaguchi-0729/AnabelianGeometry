module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.CuspidalInertia.ActualCoverInertiaCentralizer
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaEmbedding
public import Nyll.AnabelianGeometry.WeightFiltration.SameModelIsoInertia
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SameFieldPointedInertiaParameter

/-!
# The common roots parameter for the same geometric model

The source chart and its generic point are transported along the specified
scheme isomorphism. The resulting pointed map preserves each literal
boundary inertia element under the common roots parameter.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral normalizationCommAlgGaloisAction
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower

/-- The actual model comparison matches the specified ramification element
at every common roots parameter, with the same normalization prime. -/
theorem sameModelIso_boundaryInertiaLift
    {K F Ω : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [Field Ω]
    (M : CurveModel K F) {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (i : X ≅ Y) (j : Y ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F Y.functionField]
    (hfield : algebraMap F Y.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    [Algebra Y.functionField Ω] [Algebra F Ω] [IsScalarTower F Y.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    [Algebra K Ω] [IsScalarTower K F Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal] :
    let jX := i.hom ≫ j
    let hjX : DenseRange jX :=
      jX.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jX
    let _AFX : Algebra F X.functionField :=
      ((jX.denseFieldMap hjX).comp M.ffEquiv.toRingHom).toAlgebra
    let _AXΩ : Algebra X.functionField Ω := namedBaseTransportAmbientAlgebra i.symm Ω
    let _hFXΩ : IsScalarTower F X.functionField Ω :=
      sameModelIso_chart_scalarTower M i j hj hfield
    let _hSepX : IsSepClosure X.functionField Ω := namedBaseTransport_isSepClosure i.symm Ω
    let E := Set.equivOfEq (openBoundaryPlaces_comp_iso M i j)
    let QX : ∀ p : M.openBoundaryPlaces jX,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω) := fun p => Q (E p)
    let _hQX : ∀ p, (QX p).IsMaximal := fun p => inferInstanceAs ((Q (E p)).IsMaximal)
    let hpoint := sameModel_genericPoint_comp M jX j hjX hj rfl hfield i.hom rfl
    let B := namedModelPointedGroupEquiv i (X.genericExtensionMorphism Ω)
      (Y.genericExtensionMorphism Ω) hpoint
    ∀ (p : M.openBoundaryPlaces jX) (b : (primeToRootsSystem K K).inverseLimit),
      B (boundaryPlaceInertiaLift M jX hjX rfl QX p b) =
        boundaryPlaceInertiaLift M j hj hfield Q (E p) b := by
  intro jX hjX AFX AXΩ hFXΩ hSepX E QX hQX hpoint B p b
  have hsX : Function.Surjective (algebraMap F X.functionField) :=
    jX.functionFieldRingEquivOfIsOpenImmersion.surjective.comp M.ffEquiv.surjective
  have hsY : Function.Surjective (algebraMap F Y.functionField) := by
    rw [hfield]
    exact j.functionFieldRingEquivOfIsOpenImmersion.surjective.comp M.ffEquiv.surjective
  let τ := placeInertiaConstantRootsEquiv K F Ω p.val (QX p) b
  have h := genericPlaceInertiaHom_pointed_sameField_apply X Y i.hom hpoint hsX hsY
    p.val (QX p) τ
  change namedModelPointedGroupEquiv i (X.genericExtensionMorphism Ω)
      (Y.genericExtensionMorphism Ω) hpoint (genericPlaceInertiaHom X p.val (QX p) hsX τ) =
    genericPlaceInertiaHom Y p.val (QX p) hsY τ
  exact (namedModelPointedGroupEquiv_apply i (X.genericExtensionMorphism Ω)
    (Y.genericExtensionMorphism Ω) hpoint _).trans h

end AnabelianGeometry.WeightFiltration
