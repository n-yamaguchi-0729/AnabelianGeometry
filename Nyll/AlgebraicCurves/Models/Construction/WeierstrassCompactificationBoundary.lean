/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Models.Charts.AffineChartValuation
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffinePlaces
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassSmoothCompactification
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField

/-! # The boundary of the affine Weierstrass chart -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory TopologicalSpace

namespace WeierstrassCurve

universe u

variable {k : Type u} [Field k] (W : WeierstrassCurve k)
  {C : Scheme.{u}} [AlgebraicGeometry.IsIntegral C] (c : C ⟶ Spec (.of k))
  (j : W.affineScheme ⟶ C) (hj : j ≫ c = W.affineSchemeToBase)

include hj

/-- The generic field of the affine chart over the base of the given compactification. -/
def affineOpenFunctionFieldEquiv :
    let _ : Algebra k W.affineScheme.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    W.toAffine.FunctionField ≃ₐ[k] W.affineScheme.functionField := by
  intro hAlg
  let R := CommRingCat.of W.toAffine.CoordinateRing
  let _ : IsDomain R := inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
  let _ : Algebra R (Spec R).functionField := instAlgebraCarrierFunctionFieldSpec R
  refine AlgEquiv.ofCommutes (e := W.affineSchemeFunctionFieldEquiv.toRingEquiv) fun a => ?_
  change W.affineSchemeFunctionFieldEquiv (algebraMap k W.toAffine.FunctionField a) =
    baseToFunctionField (j ≫ c) a
  rw [hj]
  exact W.affineSchemeFunctionFieldEquiv_base a

variable [IsProper c] [SmoothOfRelativeDimension 1 c] [IsOpenImmersion j]

/-- The original proper model with the Weierstrass fraction field as its field coordinate. -/
def affineCompactificationModel : CurveModel k W.toAffine.FunctionField :=
  let _ : Algebra k W.affineScheme.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
  (literalOpenPairModel c j).reparametrizeField (W.affineOpenFunctionFieldEquiv c j hj).symm

/-- The proper model uses the original generic map of `Spec W.CoordinateRing`. -/
theorem affineCompactificationModel_generic :
    let M := W.affineCompactificationModel c j hj
    let ρ := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    Spec.map (CommRingCat.ofHom M.ffEquiv.symm.toRingHom) ≫
      M.C.fromSpecStalk (genericPoint M.C) = Spec.map (CommRingCat.ofHom ρ) ≫ j := by
  intro M ρ
  let _ : Algebra k W.affineScheme.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
  let P := literalOpenPairModel c j
  let e := W.affineOpenFunctionFieldEquiv c j hj
  let E : W.affineScheme.functionField ⟶ CommRingCat.of W.toAffine.FunctionField :=
    CommRingCat.ofHom e.symm.toRingHom
  let ι : CommRingCat.of W.toAffine.CoordinateRing ⟶ W.affineScheme.functionField :=
    StructureSheaf.toStalk (CommRingCat.of W.toAffine.CoordinateRing) (genericPoint W.affineScheme)
  let D : M.C.functionField ⟶ W.affineScheme.functionField :=
    CommRingCat.ofHom P.ffEquiv.symm.toRingHom
  have hInv : CommRingCat.ofHom M.ffEquiv.symm.toRingHom = D ≫ E := by
    ext a
    change (e.toRingEquiv.trans P.ffEquiv).symm a = e.symm (P.ffEquiv.symm a)
    exact RingEquiv.symm_trans_apply _ _ _
  have hι : ι ≫ E = CommRingCat.ofHom ρ := by
    let R := CommRingCat.of W.toAffine.CoordinateRing
    let _ : IsDomain R := inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
    let _ : Algebra R (Spec R).functionField := instAlgebraCarrierFunctionFieldSpec R
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => W.affineSchemeFunctionFieldEquiv.symm.commutes a
  have hOpen : W.affineScheme.fromSpecStalk (genericPoint W.affineScheme) = Spec.map ι :=
    AlgebraicGeometry.Spec.fromSpecStalk_eq' _ _
  let s : Spec M.C.functionField ⟶ C := M.C.fromSpecStalk (genericPoint M.C)
  have hGen : W.affineScheme.fromSpecStalk (genericPoint W.affineScheme) ≫ j =
      Spec.map D ≫ s := literalOpenPairModel_generic c j
  calc
    _ = Spec.map (D ≫ E) ≫ s := congrArg (fun t => Spec.map t ≫ s) hInv
    _ = (Spec.map E ≫ Spec.map D) ≫ s := congrArg (· ≫ s) (Spec.map_comp D E)
    _ = Spec.map E ≫ (Spec.map D ≫ s) := Category.assoc _ _ _
    _ = Spec.map E ≫ (W.affineScheme.fromSpecStalk (genericPoint W.affineScheme) ≫ j) :=
      congrArg (fun t => Spec.map E ≫ t) hGen.symm
    _ = Spec.map E ≫ (Spec.map ι ≫ j) := congrArg (fun t => Spec.map E ≫ (t ≫ j)) hOpen
    _ = (Spec.map E ≫ Spec.map ι) ≫ j := (Category.assoc _ _ _).symm
    _ = Spec.map (ι ≫ E) ≫ j := congrArg (· ≫ j) (Spec.map_comp ι E).symm
    _ = _ := congrArg (fun t => Spec.map t ≫ j) hι

/-- The complement of the actual Weierstrass affine scheme in any smooth proper
compactification is the point of its unique rational place at infinity. -/
theorem exists_affineCompactification_complement_singleton [CharZero k]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    let M := W.affineCompactificationModel c j hj
    ∃ x : closedPoints C, (M.placeOfPoint x).IsRational ∧ (Set.range j)ᶜ = {x.val} := by
  intro M
  let F := W.toAffine.FunctionField
  let _ : Algebra (RatFunc k) F := Affine.rationalFunctionFieldAlgebra W.toAffine
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun a =>
    (Affine.rationalFunctionFieldMap_coefficients W.toAffine a).symm
  let _ : FiniteDimensional (RatFunc k) F :=
    Module.finite_of_finrank_pos (by rw [W.affineFunctionField_finrank_ratFunc]; decide)
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  obtain ⟨w, hw, hrat, _, huniq⟩ := W.existsUnique_affineFunctionFieldPlaceAtInfinity h₁ h₃
  let x := M.placeEquiv.symm w
  have hwx : M.placeOfPoint x = w := M.placeEquiv.apply_symm_apply w
  let jM : W.affineScheme ⟶ M.C := j
  let _ : IsOpenImmersion jM := (show IsOpenImmersion j from inferInstance)
  have hclosed (z : closedPoints M.C) : z.val ∉ Set.range jM ↔ M.placeOfPoint z = w := by
    have hmem := (M.mem_range_affineChart_iff_valuationSubring _ jM _
      (W.affineCompactificationModel_generic c j hj) z).trans
      (W.affineCoordinateRing_mem_valuationSubring_iff h₁ h₃ (M.placeOfPoint z))
    constructor
    · intro hn
      apply huniq
      by_contra hne
      exact hn (hmem.mpr hne)
    · intro he hm
      exact (hmem.mp hm) (he.symm ▸ hw)
  refine ⟨x, hwx.symm ▸ hrat, ?_⟩
  ext t
  constructor
  · intro ht
    have hg : genericPoint C ∈ Set.range j := by
      apply ((genericPoint_spec C).mem_open_set_iff j.opensRange.isOpen).mpr
      exact ⟨j (genericPoint W.affineScheme), Set.mem_univ _, ⟨_, rfl⟩⟩
    have ht' : t ≠ genericPoint C := fun h => ht (h.symm ▸ hg)
    let y : closedPoints C := ⟨t, isClosed_singleton_of_ne_genericPoint c t ht'⟩
    have hy : y = x := M.placeOfPoint_bijective.injective ((hclosed y).mp ht |>.trans hwx.symm)
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hy)
  · intro ht
    rw [Set.mem_singleton_iff.mp ht]
    exact (hclosed x).mpr hwx

/-- The open chart omits exactly one place on every smooth proper Weierstrass model. -/
theorem card_affineCompactification_openBoundaryPlaces [CharZero k]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    Nat.card ((W.affineCompactificationModel c j hj).openBoundaryPlaces j) = 1 := by
  let M := W.affineCompactificationModel c j hj
  obtain ⟨x, _, hbound⟩ := W.exists_affineCompactification_complement_singleton c j hj h₁ h₃
  let jM : W.affineScheme ⟶ M.C := j
  let xM : closedPoints M.C := x
  have hboundM : (Set.range jM)ᶜ = {xM.val} := hbound
  let w : M.openBoundaryPlaces jM := ⟨M.placeEquiv xM, by
    change (M.placeEquiv.symm (M.placeEquiv xM)).val ∈ (Set.range jM)ᶜ
    rw [M.placeEquiv.symm_apply_apply, hboundM]
    exact Set.mem_singleton xM.val⟩
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨w⟩⟩
  have heq (a : M.openBoundaryPlaces jM) : M.placeEquiv.symm a.val = xM := by
    apply Subtype.ext
    have ha : (M.placeEquiv.symm a.val).val ∈ (Set.range jM)ᶜ := a.prop
    rw [hboundM] at ha
    exact Set.mem_singleton_iff.mp ha
  exact Subtype.ext (M.placeEquiv.symm.injective ((heq a).trans (heq b).symm))

end WeierstrassCurve
