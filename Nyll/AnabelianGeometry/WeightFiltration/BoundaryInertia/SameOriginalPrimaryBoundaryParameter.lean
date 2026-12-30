module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SameOriginalBoundaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveMetabelianBoundaryParameter

/-! # Pointwise primary parameters in two charts of one original curve -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance primaryBoundaryAbelianTotallyDisconnected
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

/-- Distinct coordinate fields on the same original open give the same
pointwise primary parameter at the corresponding boundary place. -/
theorem curveMetabelianBoundaryParameter_abelian_eq_of_coordinateChange
    {K F L Ω : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Field L] [Field Ω] [Algebra K F] [Algebra K L]
    [IsCurveOver K F] [IsCurveOver K L]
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
    (Q : ∀ v : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
    (R : ∀ w : N.openBoundaryPlaces l,
      Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω))
    [∀ v, (Q v).IsMaximal] [∀ w, (R w).IsMaximal]
    (C : M.C ≅ N.C) (hC : C.hom ≫ N.toBase = M.toBase) (hchart : l = j ≫ C.hom) :
    ∀ (ell : ℕ) [Fact ell.Prime],
    let I := Iso.refl X
    let hI : I.hom ≫ l = j ≫ C.hom := (Category.id_comp l).trans hchart
    let G := π₁ᵉᵗ(X.genericExtensionMorphism Ω)
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let T := (primeToRootsSystem K K).inverseLimit
    let Z := T ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) T
    ∀ (v : M.openBoundaryPlaces j) (z : Z),
      let w := boundaryPlaceEquivOfModelIso M N j l C I hI v
      let a := (curveMetabelianBoundaryParameter M j hj hfieldj Q ell v).val
      let b := (curveMetabelianBoundaryParameter N l hl hfieldl R ell w).val
      metabelianAbelianProjection P (a z) = metabelianAbelianProjection P (b z) := by
  intro ell hEll I hI G P T Z v z w a b
  let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  let U := boundaryPlaceInertiaHom M j hj hfieldj Q v
  let V := boundaryPlaceInertiaHom N l hl hfieldl R w
  have hUV : U = V := by
    apply DFunLike.ext
    intro r
    exact boundaryPlaceInertiaHom_eq_of_coordinateChange M N j l hj hl hfieldj hfieldl
      Q R C hC hchart v r
  calc
    _ = maximalProPAbelianizationEquiv ell π hπ (primaryQuotientMap ell U z) :=
      curveMetabelianBoundaryParameter_abelian M j hj hfieldj Q ell v hπ z
    _ = maximalProPAbelianizationEquiv ell π hπ (primaryQuotientMap ell V z) := by rw [hUV]
    _ = _ := (curveMetabelianBoundaryParameter_abelian N l hl hfieldl R ell w hπ z).symm

end AnabelianGeometry.WeightFiltration
