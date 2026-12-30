/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionDecompositionCriterion
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.EtaleFundamentalGroups.Inertia.CompactificationDecompositionRationalPoint

/-!
# The geometric-section criterion for actual covering neighborhoods

Containment of a full arithmetic section in the original decomposition
image gives rational points of its actual compactified covering neighborhoods.
Each constant automorphism is lifted using the section itself. Its membership
in the chosen neighborhood then forces its original generic lift to fix the
chosen cover point. The literal normalization residue calculation constructs
the rational-point morphism.

Together with finite-field compactness, this proves the criterion using the
original quotient, section, decomposition group, and compactifications.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace NeronModelInfra SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

/-- A smooth integral curve over a field is normal. -/
theorem AlgebraicCurve.CurveModel.isNormalIntegral
    {k : Type uGeom} {F : Type uField₁} [Field k] [Field F] [Algebra k F]
    (M : AlgebraicCurve.CurveModel k F) : IsNormalIntegral M.C := by
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  exact Smooth.isNormalIntegral_of_isIntegral M.toBase

/-- A curve model is locally Noetherian since its base is a field. -/
theorem AlgebraicCurve.CurveModel.isLocallyNoetherian
    {k : Type uGeom} {F : Type uField₁} [Field k] [Field F] [Algebra k F]
    (M : AlgebraicCurve.CurveModel k F) : IsLocallyNoetherian M.C :=
  LocallyOfFiniteType.isLocallyNoetherian M.toBase

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v

attribute [local instance] isIntegral_left_of_isConnected_finiteEtale

variable {k : Type uGeom} [Field k]
  {X U : Scheme.{uGeom}} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (.of k)) [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
  (κ Ω : Type uGeom) [Field κ] [Field Ω]
  [Algebra k U.functionField] [Algebra U.functionField Ω]
  [Algebra k κ] [Algebra k Ω] [Algebra κ Ω]
  [IsScalarTower k U.functionField Ω] [IsScalarTower k κ Ω]
  [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (hbase : U.fromSpecStalk (genericPoint U) ≫ (j ≫ c) =
    Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)))
  {P : Type v} [Group P] [TopologicalSpace P]
  {π : P →ₜ* Gal(κ/k)} (s : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)))
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)
  (hπ : ∀ γ : π₁ᵉᵗ(U.genericExtensionMorphism Ω),
    π (ρ γ) = arithmeticFundamentalGroupHom k κ (j ≫ c)
      (U.genericExtensionMorphism Ω) γ)

include hbase hπ in
private theorem rationalPoint_of_isGeometricAt_of_stabilizer_eq
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W)
    (H : s.Neighborhood)
    (hstab : MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w =
      ((s.neighborhoodPreimage ρ).obj H).toSubgroup)
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hgeom : s.IsGeometricAt j Ω ρ z) :
    ∃ y : SchemeHomOver (𝟙 (Spec (.of k)))
        ((connectedCoverGenericComposite W ≫ j).fromNormalization ≫ c),
      y.val (IsLocalRing.closedPoint k) =
        connectedCoverAbsoluteNormalizationMap Ω j W w z := by
  obtain ⟨-, V, hV, hne, Q, hQmax, hQz, hs⟩ := hgeom
  let : Nonempty V := hne
  let : Algebra Γ(X, V) U.functionField :=
    j.functionFieldAlgebraOfIsOpenImmersionAffine V
  have : IsFractionRing Γ(X, V) U.functionField :=
    j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
  let : Algebra X.functionField Ω :=
    ((algebraMap U.functionField Ω).comp
      j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
  let := X.affineExtensionAlgebra V Ω
  have : IsScalarTower Γ(X, V) U.functionField Ω :=
    j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
  have hΩbase : (ξ U.functionField Ω ≫ U.fromSpecStalk (genericPoint U)) ≫
      (j ≫ c) = ξ k Ω := by
    rw [Category.assoc, hbase, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField))) = _
    rw [← IsScalarTower.algebraMap_eq k U.functionField Ω]
  obtain ⟨α, hα⟩ := exists_fieldSource_arithmetic_restriction_label
    k U.functionField κ Ω (j ≫ c) (U.fromSpecStalk (genericPoint U)) hΩbase
  have hlift : ∀ σ : Gal(κ/k),
      ∃ d : normalizationDecompositionGroup Γ(X, V) U.functionField Ω Q.asIdeal,
        absoluteGenericGaloisToFundamentalGroup U Ω d.val ∈
            MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w ∧
          (d.val.restrictScalars k).restrictNormal κ = σ := by
    intro σ
    let g : (⊤ : OpenSubgroup Gal(κ/k)) := ⟨α * σ * α⁻¹, by trivial⟩
    obtain ⟨d, hd⟩ := hs (show s.hom g ∈ s.hom.toMonoidHom.range from ⟨g, rfl⟩)
    have hd' : ρ (absoluteGenericGaloisToFundamentalGroup U Ω d.val) = s.hom g := by
      rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
      exact hd
    refine ⟨d, ?_, ?_⟩
    · have hH : ρ (absoluteGenericGaloisToFundamentalGroup U Ω d.val) ∈ H.val :=
        hd'.symm ▸ H.property (show s.hom g ∈ s.hom.toMonoidHom.range from ⟨g, rfl⟩)
      rw [hstab]
      exact hH
    · have hlabel : α * (d.val.restrictScalars k).restrictNormal κ * α⁻¹ =
          α * σ * α⁻¹ := by
        calc
          α * (d.val.restrictScalars k).restrictNormal κ * α⁻¹ =
              arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
                (absoluteGenericGaloisToFundamentalGroup U Ω d.val) := by
            rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
            exact (hα d.val).symm
          _ = π (ρ (absoluteGenericGaloisToFundamentalGroup U Ω d.val)) := (hπ _).symm
          _ = π (s.hom g) := congrArg π hd'
          _ = α * σ * α⁻¹ := s.over g
      exact mul_left_cancel (mul_right_cancel hlabel)
  obtain ⟨y, hy, hpoint⟩ := exists_rationalPoint_of_samePrime_decomposition_constants
    j k κ Ω c hbase W w V hV Q hQmax hlift
  exact ⟨⟨y, hy⟩, hpoint.trans
    (congrArg (connectedCoverAbsoluteNormalizationMap Ω j W w) hQz)⟩

include hbase hπ in
/-- The rational point supplied by a geometric section is the image of its
specified original absolute-normalization point, in each actual neighborhood. -/
theorem exists_neighborhood_rationalPoint_of_isGeometricAt
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hgeom : s.IsGeometricAt j Ω ρ z) (H : s.Neighborhood) :
    ∃ y : SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom,
      y.val (IsLocalRing.closedPoint k) = connectedCoverAbsoluteNormalizationMap Ω j
        ((s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H)
        (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H) z :=
  rationalPoint_of_isGeometricAt_of_stabilizer_eq c j κ Ω hbase s ρ hπ
    ((s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H)
    (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H) H
    (openSubgroupCoverPoint_stabilizer (fiber (U.genericExtensionMorphism Ω))
      ((s.neighborhoodPreimage ρ).obj H)) z hgeom

include hbase hπ in
/-- A full arithmetic section in the original closed-point decomposition
image gives an actual rational point in every compactified covering neighborhood. -/
theorem neighborhood_rationalPoints_of_isGeometric
    (hgeom : s.IsGeometric j Ω ρ) :
    ∀ H : s.Neighborhood,
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom) := by
  intro H
  obtain ⟨z, hz⟩ := hgeom
  obtain ⟨y, -⟩ :=
    s.exists_neighborhood_rationalPoint_of_isGeometricAt c j κ Ω hbase ρ hπ z hz H
  exact ⟨y⟩

variable [Finite k] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [TotallyDisconnectedSpace P]

include hbase hπ in
/-- Over a finite field, geometricity of a full arithmetic section is
equivalent to actual rational points in all its compactified covering neighborhoods. -/
theorem isGeometric_iff_neighborhood_rationalPoints :
    s.IsGeometric j Ω ρ ↔
      ∀ H : s.Neighborhood,
        Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
          ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom) :=
  ⟨s.neighborhood_rationalPoints_of_isGeometric c j κ Ω hbase ρ hπ,
    s.isGeometric_of_neighborhood_rationalPoints c j κ Ω hbase ρ hπ⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
