module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertiaEmbedding
public import Nyll.AnabelianGeometry.WeightFiltration.ModelIsoPlaceComparison
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricFiberAmbientConjugacy
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.LinearAmbientInertiaParameter

/-!
# Linear geometric scheme maps preserve the actual roots parameter

The chosen path is induced by the lift of the actual function-field map.
For every corresponding pair of boundary places, transport of the prime
identifies the inertia elements at each common roots parameter.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

/-- The model coordinates surject onto the function field of an open chart. -/
theorem coordinateMap_surjective
    {K F : Type} [Field K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j) [Algebra F X.functionField]
    (hfield : algebraMap F X.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom) :
    Function.Surjective (algebraMap F X.functionField) := by
  rw [hfield]
  exact j.functionFieldRingEquivOfIsOpenImmersion.surjective.comp M.ffEquiv.surjective

/-- The original geometric group map of a linear model isomorphism carries
each original boundary root parameter to the same parameter at its actual
target place and transported normalization prime. -/
theorem exists_modelIso_boundaryInertiaLift_transport
    {K F L Ω Λ : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Field L] [Algebra K F] [Algebra K L] [Field Ω] [Field Λ]
    (M : CurveModel K F) (N : CurveModel K L)
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (jX : X ⟶ M.C) (jY : Y ⟶ N.C) [IsOpenImmersion jX] [IsOpenImmersion jY]
    (hjX : DenseRange jX) (hjY : DenseRange jY)
    [Algebra F X.functionField] [Algebra L Y.functionField]
    (hfieldX : algebraMap F X.functionField = (jX.denseFieldMap hjX).comp M.ffEquiv.toRingHom)
    (hfieldY : algebraMap L Y.functionField = (jY.denseFieldMap hjY).comp N.ffEquiv.toRingHom)
    [Algebra X.functionField Ω] [Algebra Y.functionField Λ] [Algebra F Ω] [Algebra L Λ]
    [IsScalarTower F X.functionField Ω] [IsScalarTower L Y.functionField Λ]
    [Algebra K Ω] [Algebra K Λ] [IsScalarTower K F Ω] [IsScalarTower K L Λ]
    [IsSepClosed Ω] [IsSepClosed Λ]
    [Module.IsTorsionFree X.functionField Ω] [Module.IsTorsionFree Y.functionField Λ]
    [IsAlgClosure X.functionField Ω] [IsAlgClosure Y.functionField Λ]
    [IsSepClosure X.functionField Ω] [IsSepClosure Y.functionField Λ]
    [IsSepClosure F Ω] [IsSepClosure L Λ]
    [∀ v : M.openBoundaryPlaces jX, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces jX, IsScalarTower v.val.toValuationSubring F Ω]
    [∀ v : M.openBoundaryPlaces jX, IsScalarTower K v.val.toValuationSubring Ω]
    [∀ w : N.openBoundaryPlaces jY, Algebra w.val.toValuationSubring Λ]
    [∀ w : N.openBoundaryPlaces jY, IsScalarTower w.val.toValuationSubring L Λ]
    [∀ w : N.openBoundaryPlaces jY, IsScalarTower K w.val.toValuationSubring Λ]
    (Q : ∀ v : M.openBoundaryPlaces jX,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal]
    (C : M.C ≅ N.C) (hC : C.hom ≫ N.toBase = M.toBase)
    (I : X ≅ Y) (hi : I.hom ≫ jY = jX ≫ C.hom) :
    let x := X.genericExtensionMorphism Ω
    let y := Y.genericExtensionMorphism Λ
    let hsurj := coordinateMap_surjective N jY hjY hfieldY
    ∃ (a : Λ ≃ₐ[K] Ω)
      (hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x ≫ I.hom),
      let t := eqToIso (congrArg fiber hpt.symm) ≪≫
        (fiberSourceIso y (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
      ∀ v : M.openBoundaryPlaces jX,
        let w := boundaryPlaceEquivOfModelIso M N jX jY C I hi v
        ∃ (R : Ideal (normalizationCommAlgCat w.val.toValuationSubring Λ)) (hR : R.IsMaximal),
          let : R.IsMaximal := hR
          ∀ b : (primeToRootsSystem K K).inverseLimit,
            t.conjAut (fundamentalGroupHom I.hom x
                (boundaryPlaceInertiaLift M jX hjX hfieldX Q v b)) =
              genericPlaceInertiaHom Y w.val R hsurj
                (placeInertiaConstantRootsEquiv K L Λ w.val R b) := by
  intro x y hsurj
  let φ := modelIsoFieldEquiv M N C hC
  obtain ⟨a₀, ha₀, hpt₀⟩ := exists_schemeIso_genericAmbientEquiv I Ω Λ
  have ha (z : L) : a₀ (algebraMap L Λ z) = algebraMap F Ω (φ z) := by
    rw [IsScalarTower.algebraMap_apply L Y.functionField Λ, ha₀,
      modelIsoFieldEquiv_open_square M N jX jY hjX hjY hfieldX hfieldY C hC I hi,
      ← IsScalarTower.algebraMap_apply F X.functionField Ω]
  have hLinear (z : K) : a₀ (algebraMap K Λ z) = algebraMap K Ω z := by
    calc
      a₀ (algebraMap K Λ z) = a₀ (algebraMap L Λ (algebraMap K L z)) :=
        congrArg a₀ (IsScalarTower.algebraMap_apply K L Λ z)
      _ = algebraMap F Ω (φ (algebraMap K L z)) := ha _
      _ = algebraMap F Ω (algebraMap K F z) := congrArg (algebraMap F Ω) (φ.commutes z)
      _ = algebraMap K Ω z := (IsScalarTower.algebraMap_apply K F Ω z).symm
  let a : Λ ≃ₐ[K] Ω := AlgEquiv.ofCommutes a₀ hLinear
  have hpt : Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ y = x ≫ I.hom := hpt₀
  refine ⟨a, hpt, ?_⟩
  intro t v w
  have hw := boundaryPlaceEquivOfModelIso_fieldPlace M N jX jY C hC I hi v
  obtain ⟨R, hR, hparam⟩ := exists_linearAmbient_inertia_parameter K L F Λ Ω w.val v.val
    φ a ha hw (Q v)
  refine ⟨R, hR, ?_⟩
  intro maxR b
  let σ₀ := actualNormalizationInertiaElement v.val.toValuationSubring F Ω (Q v)
    (placeInertiaConstantRootsEquiv K F Ω v.val (Q v) b)
  let τ₀ := actualNormalizationInertiaElement w.val.toValuationSubring L Λ R
    (placeInertiaConstantRootsEquiv K L Λ w.val R b)
  let hsurjX := coordinateMap_surjective M jX hjX hfieldX
  let σ := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) hsurjX σ₀
  let τ := AlgEquiv.extendScalarsHomOfSurjective (A := Λ) hsurj τ₀
  have h (z : Λ) : a.toRingEquiv (τ z) = σ (a.toRingEquiv z) := hparam b z
  exact geometricIso_fiber_conj_of_ambient I Ω Λ a.toRingEquiv hpt σ τ h

end AnabelianGeometry.WeightFiltration
