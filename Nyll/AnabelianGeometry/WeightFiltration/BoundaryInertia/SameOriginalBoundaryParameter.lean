module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisPointedSquare
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.BoundaryPrimeParameterPointwise
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.LinearModelInertiaParameter

/-!
# The same geometric boundary parameter in two coordinate charts

The identity map on the original geometric open identifies the two actual
boundary parameters pointwise. This comparison includes the same common roots
parameter and arbitrary selected maximal normalization primes.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

private theorem abelianized_identity_pointed_comparison
    {X : Scheme} [ConnectedSpace X]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (t : fiber (x ≫ 𝟙 X) ≅ fiber x) (z : π₁ᵉᵗ(x)) :
    TopologicalAbelianization.mk _ (t.conjAut (fundamentalGroupHom (𝟙 X) x z)) =
      TopologicalAbelianization.mk _ z := by
  let s := eqToIso (congrArg fiber (Category.comp_id x))
  let u := s.symm ≪≫ t
  have hst : s ≪≫ u = t := by
    simp only [u, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hs : s.conjAut (fundamentalGroupHom (𝟙 X) x z) = z := by
    have h := pointedGroupMap_eq_conj_of_equal_point (𝟙 X) x x (Category.comp_id x) z
    rw [pointedFundamentalGroupHom_id] at h
    exact h.symm
  have hconj : u.conjAut z = Aut.of u * z * (Aut.of u)⁻¹ := by
    apply Aut.ext
    rw [Iso.conjAut_apply]
    simp only [Aut.mul_asIso, Aut.inv_asIso]
  rw [← hst, Iso.trans_conjAut, hs, hconj, map_mul, map_mul, map_inv]
  rw [mul_comm (TopologicalAbelianization.mk _ (Aut.of u)) (TopologicalAbelianization.mk _ z),
    mul_inv_cancel_right]

/-- Pointwise primary inertia is independent of a projective coordinate
change on the same original open, at its same original generic point. -/
theorem boundaryPlaceInertiaHom_eq_of_coordinateChange
    {K F L Ω : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Field L] [Field Ω] [Algebra K F] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K L)
    {X : Scheme} [IsIntegral X] [ConnectedSpace X] [CompactSpace X]
    (j : X ⟶ M.C) (l : X ⟶ N.C) [IsOpenImmersion j] [IsOpenImmersion l]
    (hj : DenseRange j) (hl : DenseRange l)
    [Algebra F X.functionField] [Algebra L X.functionField]
    (hfieldj : algebraMap F X.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    (hfieldl : algebraMap L X.functionField = (l.denseFieldMap hl).comp N.ffEquiv.toRingHom)
    [Algebra X.functionField Ω] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F X.functionField Ω] [IsScalarTower L X.functionField Ω]
    [Algebra K Ω] [IsScalarTower K F Ω] [IsScalarTower K L Ω]
    [IsSepClosed Ω] [Module.IsTorsionFree X.functionField Ω] [IsAlgClosure X.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosure F Ω] [IsSepClosure L Ω]
    [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower v.val.toValuationSubring F Ω]
    [∀ v : M.openBoundaryPlaces j, IsScalarTower K v.val.toValuationSubring Ω]
    [∀ w : N.openBoundaryPlaces l, Algebra w.val.toValuationSubring Ω]
    [∀ w : N.openBoundaryPlaces l, IsScalarTower w.val.toValuationSubring L Ω]
    [∀ w : N.openBoundaryPlaces l, IsScalarTower K w.val.toValuationSubring Ω]
    (Q : ∀ v : M.openBoundaryPlaces j, Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    (R : ∀ w : N.openBoundaryPlaces l, Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal] [∀ w, (R w).IsMaximal]
    (C : M.C ≅ N.C) (hC : C.hom ≫ N.toBase = M.toBase) (hchart : l = j ≫ C.hom) :
    let I := Iso.refl X
    let hI : I.hom ≫ l = j ≫ C.hom := (Category.id_comp l).trans hchart
    ∀ (v : M.openBoundaryPlaces j) (b : (primeToRootsSystem K K).inverseLimit),
      let w := boundaryPlaceEquivOfModelIso M N j l C I hI v
      boundaryPlaceInertiaHom M j hj hfieldj Q v b =
        boundaryPlaceInertiaHom N l hl hfieldl R w b := by
  intro I hI v b w
  let x := X.genericExtensionMorphism Ω
  obtain ⟨a, ha, h⟩ := exists_modelIso_boundaryInertiaLift_transport (Λ := Ω)
    M N j l hj hl hfieldj hfieldl Q C hC I hI
  let t := eqToIso (congrArg fiber ha.symm) ≪≫
    (fiberSourceIso x (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)).symm
  obtain ⟨S, hS, hp⟩ := h v
  let _ : S.IsMaximal := hS
  let z := boundaryPlaceInertiaLift M j hj hfieldj Q v b
  have hs : Function.Surjective (algebraMap L X.functionField) := by
    rw [hfieldl]
    exact l.functionFieldRingEquivOfIsOpenImmersion.surjective.comp N.ffEquiv.surjective
  have hR := boundaryPlaceInertiaHom_apply_of_maximal N l hl hfieldl R w S hs b
  exact (abelianized_identity_pointed_comparison x t z).symm.trans
    ((congrArg (TopologicalAbelianization.mk _) (hp b)).trans hR.symm)

end AnabelianGeometry.WeightFiltration
