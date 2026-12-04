/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionAbsolutePoint
public import Nyll.EtaleFundamentalGroups.Inertia.CompactificationRationalDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationDecompositionClosed
public import Nyll.EtaleFundamentalGroups.Inertia.DecompositionImageIntersection

/-!
# Geometric sections from actual compactified covering neighborhoods

A geometric section is contained in the image of the original decomposition
group at a point of the actual absolute normalization over a closed point
of the ambient scheme. A literal affine integral-closure prime records that
point and the original field-source Galois map; maximality and the chart
identity are part of the geometric witness.

For a section over the whole constant Galois group, actual rational points
in all compactified covering neighborhoods supply such a geometric point.
The proof constructs one absolute-normalization point, proves its base is
closed, and derives the arithmetic projection of every neighborhood
intersection from its actual rational-point local ring.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace NeronModelInfra SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v w a b d

private local instance connectedLeftIntegral
    {U : Scheme.{uGeom}} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

private theorem image_mem_neighborhood_of_coverPoint_stabilizer
    {C : Type a} [Category.{b} C] [GaloisCategory C]
    (F : C ⥤ FintypeCat.{d}) [FiberFunctor F]
    {P : Type v} {Γ : Type w} [Group P] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Γ]
    {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
    (ρ : Aut F →ₜ* P) (H : s.Neighborhood) (g : Aut F)
    (hg : g ∈ MulAction.stabilizer (Aut F) (s.coverPoint F ρ H)) : ρ g ∈ H.val := by
  have hstab : MulAction.stabilizer (Aut F) (s.coverPoint F ρ H) =
      ((s.neighborhoodPreimage ρ).obj H).toSubgroup :=
    openSubgroupCoverPoint_stabilizer F ((s.neighborhoodPreimage ρ).obj H)
  have h : g ∈ ((s.neighborhoodPreimage ρ).obj H).toSubgroup :=
    Eq.mp (congrArg (fun K : Subgroup (Aut F) => g ∈ K) hstab) hg
  exact h

private theorem genericPoint_coverPoint_stabilizer_le
    {U : Scheme.{uGeom}} [IsIntegral U]
    (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω] [IsSepClosed Ω]
    {P : Type v} {Γ : Type w} [Group P] [Group Γ]
    [TopologicalSpace P] [TopologicalSpace Γ]
    {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
    (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P) (H : s.Neighborhood) :
    MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω)
        (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H) ≤
      H.val.toSubgroup.comap ρ.toMonoidHom :=
  image_mem_neighborhood_of_coverPoint_stabilizer
    (fiber (U.genericExtensionMorphism Ω)) s ρ H

section Predicate

variable {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {P : Type v} {Γ : Type w} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)

/-- Geometricity at a specified actual normalization point uses its original
decomposition inclusion. The affine prime represents that same point. -/
def IsGeometricAt (z : (U.genericExtensionMorphism Ω ≫ j).normalization) : Prop :=
  IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} ∧
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (hne : Nonempty V),
      let : Nonempty V := hne
      let : Algebra Γ(X, V) U.functionField :=
        j.functionFieldAlgebraOfIsOpenImmersionAffine V
      let : IsFractionRing Γ(X, V) U.functionField :=
        j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
      let : Algebra X.functionField Ω :=
        ((algebraMap U.functionField Ω).comp
          j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
      let := X.affineExtensionAlgebra V Ω
      let : IsScalarTower Γ(X, V) U.functionField Ω :=
        j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
      ∃ Q : PrimeSpectrum (normalizationCommAlgCat Γ(X, V) Ω),
        Q.asIdeal.IsMaximal ∧ openGenericNormalizationChart j Ω V hV Q = z ∧
          s.hom.toMonoidHom.range ≤
            (((ρ.comp (fieldSourceAbsoluteGaloisHom U.functionField Ω
              (U.fromSpecStalk (genericPoint U)))).toMonoidHom).comp
                (normalizationDecompositionInclusion Γ(X, V) U.functionField Ω
                  Q.asIdeal)).range

/-- Geometricity uses an actual normalization point above a closed base point
and the image of its original normalization decomposition inclusion. -/
def IsGeometric : Prop :=
  ∃ z : (U.genericExtensionMorphism Ω ≫ j).normalization, s.IsGeometricAt j Ω ρ z

end Predicate

private theorem isClosed_base_of_absoluteNormalization_rationalPoint
    {k : Type uGeom} [Field k] {X U : Scheme.{uGeom}}
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
    (c : X ⟶ Spec (.of k)) (j : U ⟶ X)
    (Ω : Type uGeom) [Field Ω] [IsSepClosed Ω] [Algebra U.functionField Ω]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W)
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (y : Spec (.of k) ⟶ (connectedCoverGenericComposite W ≫ j).normalization)
    (hy : y ≫ ((connectedCoverGenericComposite W ≫ j).fromNormalization ≫ c) = 𝟙 _)
    (hz : connectedCoverAbsoluteNormalizationMap Ω j W w z = y (IsLocalRing.closedPoint k)) :
    IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} := by
  let x : Spec (.of k) ⟶ X :=
    y ≫ (connectedCoverGenericComposite W ≫ j).fromNormalization
  have hx : x ≫ c = 𝟙 _ :=
    (Category.assoc y (connectedCoverGenericComposite W ≫ j).fromNormalization c).trans hy
  have : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id c x hx
  have hrange : Set.range x = {x (IsLocalRing.closedPoint k)} :=
    Set.range_eq_singleton_iff.mpr fun a => congrArg x (Subsingleton.elim _ _)
  have hxclosed : IsClosed ({x (IsLocalRing.closedPoint k)} : Set X) := by
    rw [← hrange]
    exact x.isClosedEmbedding.isClosed_range
  have hmap := congrArg (fun f => f z)
    (connectedCoverAbsoluteNormalizationMap_fromNormalization Ω j W w)
  have hzx : (U.genericExtensionMorphism Ω ≫ j).fromNormalization z =
      x (IsLocalRing.closedPoint k) := hmap.symm.trans
    (congrArg (connectedCoverGenericComposite W ≫ j).fromNormalization hz)
  exact hzx.symm ▸ hxclosed

section Criterion

variable {k : Type uGeom} [Field k] [Finite k]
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
  {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  {π : P →ₜ* Gal(κ/k)} (s : ArithmeticSection π (⊤ : OpenSubgroup Gal(κ/k)))
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)
  (hπ : ∀ γ : π₁ᵉᵗ(U.genericExtensionMorphism Ω),
    π (ρ γ) = arithmeticFundamentalGroupHom k κ (j ≫ c)
      (U.genericExtensionMorphism Ω) γ)

omit [Finite k] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [TotallyDisconnectedSpace P] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsProper c] in
include hbase hπ in
private theorem samePrime_neighborhood_intersection_projects
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V] :
    let : Algebra Γ(X, V) U.functionField :=
      j.functionFieldAlgebraOfIsOpenImmersionAffine V
    let : IsFractionRing Γ(X, V) U.functionField :=
      j.functionField_isFractionRing_of_isOpenImmersionAffine V hV
    let : Algebra X.functionField Ω :=
      ((algebraMap U.functionField Ω).comp
        j.functionFieldRingEquivOfIsOpenImmersion.toRingHom).toAlgebra
    let := X.affineExtensionAlgebra V Ω
    let : IsScalarTower Γ(X, V) U.functionField Ω :=
      j.functionField_isScalarTower_of_isOpenImmersionAffine V Ω
    ∀ (Q : PrimeSpectrum (normalizationCommAlgCat Γ(X, V) Ω)) (H : s.Neighborhood)
      (y : SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom),
      connectedCoverAbsoluteNormalizationMap Ω j
          ((s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H)
          (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H)
          (openGenericNormalizationChart j Ω V hV Q) = y.val (IsLocalRing.closedPoint k) →
      ∀ g : Gal(κ/k), ∃ x : P,
        x ∈ ((ρ.comp (fieldSourceAbsoluteGaloisHom U.functionField Ω
          (U.fromSpecStalk (genericPoint U)))).toMonoidHom.comp
            (normalizationDecompositionInclusion Γ(X, V) U.functionField Ω
              Q.asIdeal)).range ⊓ H.val.toSubgroup ∧ π x = g := by
  intro instAF fracAF instXΩ instAΩ towerAFΩ Q H y hQy g
  let W := (s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H
  let w := s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H
  let y' : Spec (.of k) ⟶ (connectedCoverGenericComposite W ≫ j).normalization := y.val
  have hy' : y' ≫ ((connectedCoverGenericComposite W ≫ j).fromNormalization ≫ c) = 𝟙 _ :=
    y.property
  have hQy' : connectedCoverAbsoluteNormalizationMap Ω j W w
      (openGenericNormalizationChart j Ω V hV Q) = y' (IsLocalRing.closedPoint k) := hQy
  exact exists_samePrime_decomposition_image_inf_of_rationalPoint
    (X := X) (U := U) j k κ Ω c hbase W w ρ π hπ H.val.toSubgroup
    (genericPoint_coverPoint_stabilizer_le Ω s ρ H) V hV Q y' hy' hQy' g

include hbase hπ in
omit [Finite k] [IsNormalIntegral X] [IsLocallyNoetherian X] [IsProper c] in
/-- A specified absolute-normalization point above rational points in all
actual neighborhoods contains the original section in its decomposition image.
The point is retained, so its membership in the original open can be used. -/
theorem isGeometricAt_of_neighborhood_rationalPoints
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : ∀ H : s.Neighborhood,
      ∃ y : SchemeHomOver (𝟙 (Spec (.of k)))
          ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom,
        connectedCoverAbsoluteNormalizationMap Ω j
          ((s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H)
          (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H) z =
            y.val (IsLocalRing.closedPoint k)) :
    s.IsGeometricAt j Ω ρ z := by
  let Htop : s.Neighborhood := ⟨⊤, le_top⟩
  let Wtop := (s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj Htop
  let wtop := s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ Htop
  obtain ⟨y, hyz⟩ := hz Htop
  have hclosed := isClosed_base_of_absoluteNormalization_rationalPoint
    c j Ω Wtop wtop z y.val y.property hyz
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X) (U := ⊤)
    (x := (U.genericExtensionMorphism Ω ≫ j).fromNormalization z) (by trivial)
  let : Nonempty V := ⟨⟨(U.genericExtensionMorphism Ω ≫ j).fromNormalization z, hzV⟩⟩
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
  obtain ⟨Q, hQ, -, hQmax⟩ :=
    exists_openGenericNormalizationChart_maximalPoint j Ω V hV z hzV hclosed
  let q : Gal(Ω/U.functionField) →ₜ* P :=
    ρ.comp (fieldSourceAbsoluteGaloisHom U.functionField Ω
      (U.fromSpecStalk (genericPoint U)))
  let D := normalizationDecompositionImageClosedSubgroup Γ(X, V) U.functionField Ω
    Q.asIdeal q
  have : CompactSpace (⊤ : OpenSubgroup Gal(κ/k)) :=
    isCompact_iff_compactSpace.mp (IsClosed.isCompact
      (⊤ : OpenSubgroup Gal(κ/k)).isClosed)
  have hD : s.hom.toMonoidHom.range ≤ (D : Subgroup P) := by
    apply s.range_le_of_neighborhoods_project D
    intro H g
    let W := (s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H
    let w := s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H
    obtain ⟨yH, hyH⟩ := hz H
    have hQy : connectedCoverAbsoluteNormalizationMap Ω j W w
        (openGenericNormalizationChart j Ω V hV Q) = yH.val (IsLocalRing.closedPoint k) :=
      (congrArg (connectedCoverAbsoluteNormalizationMap Ω j W w) hQ).trans hyH
    exact samePrime_neighborhood_intersection_projects c j κ Ω hbase s ρ hπ
      V hV Q H yH hQy g.val
  exact ⟨hclosed, V, hV, inferInstance, Q, hQmax, hQ, hD⟩

include hbase hπ in
/-- Actual rational points in every compactified covering neighborhood make
a section of the full constant Galois group geometric at one actual closed
normalization point, for the original quotient and arithmetic map. -/
theorem isGeometric_of_neighborhood_rationalPoints
    (h : ∀ H : s.Neighborhood,
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.compactificationDiagram c j (U.genericExtensionMorphism Ω) ρ).obj H).hom)) :
    s.IsGeometric j Ω ρ := by
  obtain ⟨z, hz⟩ := s.exists_absolutePoint_of_neighborhood_rationalPoints c j Ω ρ h
  exact ⟨z, s.isGeometricAt_of_neighborhood_rationalPoints c j κ Ω hbase ρ hπ z hz⟩

end Criterion

end AnabelianGeometry.FiniteField.ArithmeticSection
