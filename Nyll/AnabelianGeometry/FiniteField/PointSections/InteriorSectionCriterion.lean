/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RationalPointTower
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionGeometricRationalPoints
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AbsoluteCompactificationPoint
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.SchemeTheory.Normalization.OpenGenericExtension
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationBoundary
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Interior sections and the original open covering neighborhoods

A full arithmetic section belongs to an interior point precisely when all
of its actual open covering neighborhoods have a rational point. These
are the original finite étale covers, before compactification. Finiteness
over the finite base field gives a compatible family of open rational
points; its image in the actual compactification tower retains its common
base point in the original open.

The criterion is stated for actual sections and for actual first-cover
point families. No identification of raw section germs with cohomology
classes is used. Extracting the open rational-point counts from the marked
mixed quotient is a separate cohomological assertion.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace NeronModelInfra SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe v w

private local instance connectedLeftIntegral
    {U : Scheme.{uGeom}} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

section OpenTower

variable {k : Type uGeom} [Field k] {U : Scheme.{uGeom}} [IsIntegral U] [IsNormalIntegral U]
  (c : U ⟶ Spec (.of k))
  {Ω : Type uGeom} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ U)
  {P : Type v} {Γ : Type w} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(xi) →ₜ* P)

/-- The original open covering neighborhoods, with their actual structure maps. -/
def openCoverDiagram : s.Neighborhood ⥤ Over (Spec (.of k)) :=
  s.coverDiagram (fiber xi) ρ ⋙ FiniteEtale.forget U ⋙ Over.map c

instance openCoverDiagram_quasiCompact [QuasiCompact c] (H : s.Neighborhood) :
    QuasiCompact ((s.openCoverDiagram c xi ρ).obj H).hom := by
  change QuasiCompact (((s.coverDiagram (fiber xi) ρ).obj H).hom ≫ c)
  infer_instance

instance openCoverDiagram_locallyOfFiniteType [LocallyOfFiniteType c]
    (H : s.Neighborhood) :
    LocallyOfFiniteType ((s.openCoverDiagram c xi ρ).obj H).hom := by
  change LocallyOfFiniteType (((s.coverDiagram (fiber xi) ρ).obj H).hom ≫ c)
  infer_instance

omit [IsNormalIntegral U] in
/-- Actual finite-type open neighborhoods have a compatible rational point
if and only if each individual neighborhood has a rational point. -/
theorem nonempty_openCoverPointTower_iff [Finite k] [QuasiCompact c]
    [LocallyOfFiniteType c] :
    Nonempty (rationalPointSystem k (s.openCoverDiagram c xi ρ)).inverseLimit ↔
      ∀ H : s.Neighborhood,
        Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
          ((s.openCoverDiagram c xi ρ).obj H).hom) :=
  nonempty_finiteTypeRationalPointTower_iff k (s.openCoverDiagram c xi ρ)
    s.neighborhoods_directed

end OpenTower

section Predicate

variable {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {P : Type v} {Γ : Type w} [Group P] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Γ]
  {π : P →ₜ* Γ} {G : OpenSubgroup Γ} (s : ArithmeticSection π G)
  (ρ : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* P)

/-- Geometricity at a point above the original open subscheme. -/
def IsInteriorGeometric : Prop :=
  ∃ z : (U.genericExtensionMorphism Ω ≫ j).normalization,
    (U.genericExtensionMorphism Ω ≫ j).fromNormalization z ∈ Set.range j ∧
      s.IsGeometricAt j Ω ρ z

end Predicate

section FirstCover

variable {X U : Scheme.{uGeom}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (j : U ⟶ X) [IsOpenImmersion j]
  (Ω : Type uGeom) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)
  {G : OpenSubgroup Γ} (s : ArithmeticSection (arithmeticFirstProjection π) G)

/-- The specified absolute point has exactly its actual first-cover
decomposition stabilizer. This retains the base point in the open criterion. -/
theorem isGeometricAt_iff_firstCover_stabilizer
    (z : (U.genericExtensionMorphism Ω ≫ j).normalization) :
    s.IsGeometricAt j Ω (arithmeticFirstMk π.toMonoidHom.ker) z ↔
      IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z} ∧
        s.hom.toMonoidHom.range ≤
          MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
            (firstCoverNormalizationPointMk j Ω π z) := by
  constructor
  · rintro ⟨hclosed, V, hV, hne, Q, -, hQ, hs⟩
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
    refine ⟨hclosed, ?_⟩
    have hstab := firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q
    rw [hQ] at hstab
    rw [hstab]
    exact hs
  · rintro ⟨hclosed, hs⟩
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
    refine ⟨hclosed, V, hV, inferInstance, Q, hQmax, hQ, ?_⟩
    have hstab := firstCoverNormalizationPoint_stabilizer_chart j Ω π V hV Q
    rw [hQ] at hstab
    rw [hstab] at hs
    exact hs

/-- Interior geometricity refers precisely to the actual first-cover point
families whose original base point lies in the open subscheme. -/
theorem isInteriorGeometric_iff_exists_firstCoverNormalizationPoint :
    s.IsInteriorGeometric j Ω (arithmeticFirstMk π.toMonoidHom.ker) ↔
      ∃ x : FirstCoverNormalizationPoint j Ω π,
        IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X) ∧
          firstCoverNormalizationBase j Ω π x ∈ Set.range j ∧
            s.hom.toMonoidHom.range ≤
              MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker) x := by
  constructor
  · rintro ⟨z, hzopen, hz⟩
    obtain ⟨hclosed, hs⟩ := (s.isGeometricAt_iff_firstCover_stabilizer j Ω π z).mp hz
    exact ⟨firstCoverNormalizationPointMk j Ω π z, hclosed, hzopen, hs⟩
  · rintro ⟨x, hclosed, hopen, hs⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    exact ⟨z, hopen, (s.isGeometricAt_iff_firstCover_stabilizer j Ω π z).mpr ⟨hclosed, hs⟩⟩

end FirstCover

section Criterion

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
  (hπ : ∀ γ, π (ρ γ) = arithmeticFundamentalGroupHom k κ (j ≫ c)
    (U.genericExtensionMorphism Ω) γ)

include hbase hπ in
/-- A section in the original decomposition image of an interior point gives
an actual rational point of every original open covering neighborhood. -/
theorem openNeighborhood_rationalPoints_of_isInteriorGeometric
    (hs : s.IsInteriorGeometric j Ω ρ) :
    ∀ H : s.Neighborhood,
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.openCoverDiagram (j ≫ c) (U.genericExtensionMorphism Ω) ρ).obj H).hom) := by
  obtain ⟨z, hzopen, hz⟩ := hs
  intro H
  let W := (s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ).obj H
  let w := s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H
  let i := connectedCoverCompactificationInclusion j W
  obtain ⟨y, hy⟩ :=
    s.exists_neighborhood_rationalPoint_of_isGeometricAt c j κ Ω hbase ρ hπ z hz H
  have hmap : (connectedCoverGenericComposite W ≫ j).fromNormalization
      (connectedCoverAbsoluteNormalizationMap Ω j W w z) =
        (U.genericExtensionMorphism Ω ≫ j).fromNormalization z :=
    congrArg (fun f => f z) (connectedCoverAbsoluteNormalizationMap_fromNormalization Ω j W w)
  have hrange : Set.range y.val ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    change y.val t ∈ Set.range (connectedCoverCompactificationInclusion j W)
    rw [range_connectedCoverCompactificationInclusion]
    change (connectedCoverGenericComposite W ≫ j).fromNormalization (y.val t) ∈ Set.range j
    rw [show t = IsLocalRing.closedPoint k from Subsingleton.elim _ _, hy, hmap]
    exact hzopen
  let u : Spec (.of k) ⟶ W.left := IsOpenImmersion.lift i y.val hrange
  have hu : u ≫ i = y.val := IsOpenImmersion.lift_fac i y.val hrange
  refine ⟨⟨u, ?_⟩⟩
  change u ≫ (W.hom ≫ (j ≫ c)) = 𝟙 _
  calc
    u ≫ (W.hom ≫ (j ≫ c)) =
        u ≫ (i ≫ ((connectedCoverGenericComposite W ≫ j).fromNormalization ≫ c)) := by
      rw [← Category.assoc W.hom j c, ← connectedCoverCompactificationInclusion_comp j W,
        Category.assoc]
    _ = y.val ≫ ((connectedCoverGenericComposite W ≫ j).fromNormalization ≫ c) := by
      exact (Category.assoc u i
        ((connectedCoverGenericComposite W ≫ j).fromNormalization ≫ c)).symm.trans
        (congrArg (fun q : Spec (.of k) ⟶ (connectedCoverGenericComposite W ≫ j).normalization =>
          q ≫ ((connectedCoverGenericComposite W ≫ j).fromNormalization ≫ c)) hu)
    _ = 𝟙 _ := y.property

variable [Finite k] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [TotallyDisconnectedSpace P]

omit [IsNormalIntegral X] [IsLocallyNoetherian X] in
include hbase hπ in
/-- Compatible open rational points produce one specified original
normalization point over the open, and place the section in its decomposition
image. The compatible family is constructed from finite sets of actual points. -/
theorem isInteriorGeometric_of_openNeighborhood_rationalPoints
    (h : ∀ H : s.Neighborhood,
      Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
        ((s.openCoverDiagram (j ≫ c) (U.genericExtensionMorphism Ω) ρ).obj H).hom)) :
    s.IsInteriorGeometric j Ω ρ := by
  obtain ⟨a⟩ :=
    (s.nonempty_openCoverPointTower_iff (j ≫ c) (U.genericExtensionMorphism Ω) ρ).mpr h
  let D := s.coverDiagram (fiber (U.genericExtensionMorphism Ω)) ρ
  let y (H : s.Neighborhood) :
      Spec (.of k) ⟶ (connectedCoverGenericComposite (D.obj H) ≫ j).normalization :=
    (a.val H).val ≫ connectedCoverCompactificationInclusion j (D.obj H)
  have hy (H : s.Neighborhood) : y H ≫
      ((connectedCoverGenericComposite (D.obj H) ≫ j).fromNormalization ≫ c) = 𝟙 _ := by
    let W := D.obj H
    let p : Spec (.of k) ⟶ W.left := (a.val H).val
    let i := connectedCoverCompactificationInclusion j W
    let r := (connectedCoverGenericComposite W ≫ j).fromNormalization
    have hi : i ≫ r = W.hom ≫ j := connectedCoverCompactificationInclusion_comp j W
    have hc : i ≫ (r ≫ c) = W.hom ≫ (j ≫ c) :=
      (Category.assoc i r c).symm.trans
        ((congrArg (fun q : W.left ⟶ X => q ≫ c) hi).trans (Category.assoc W.hom j c))
    exact (Category.assoc p i (r ≫ c)).trans
      ((congrArg (fun q : W.left ⟶ Spec (.of k) => p ≫ q) hc).trans (a.val H).property)
  have ha := (rationalPointSystem_compatible_iff k
    (s.openCoverDiagram (j ≫ c) (U.genericExtensionMorphism Ω) ρ) a.val).mp a.property
  have hcompat (H K : s.Neighborhood) (hHK : H ≤ K) :
      y H ≫ connectedCoverCompactificationMap j (D.map (homOfLE hHK)) = y K := by
    have haHK : (a.val H).val ≫ (D.map (homOfLE hHK)).left = (a.val K).val := ha H K hHK
    let iH := connectedCoverCompactificationInclusion j (D.obj H)
    let iK := connectedCoverCompactificationInclusion j (D.obj K)
    let f : (D.obj H).left ⟶ (D.obj K).left := (D.map (homOfLE hHK)).left
    let v := connectedCoverCompactificationMap j (D.map (homOfLE hHK))
    let pH : Spec (.of k) ⟶ (D.obj H).left := (a.val H).val
    have hn : iH ≫ v = f ≫ iK :=
      connectedCoverCompactificationInclusion_naturality j (D.map (homOfLE hHK))
    exact (Category.assoc pH iH v).trans
      ((congrArg (fun q : (D.obj H).left ⟶
          (connectedCoverGenericComposite (D.obj K) ≫ j).normalization => pH ≫ q) hn).trans
        ((Category.assoc pH f iK).symm.trans
          (congrArg (fun q : Spec (.of k) ⟶ (D.obj K).left => q ≫ iK) haHK)))
  obtain ⟨z, hz⟩ := exists_absoluteNormalizationPoint_of_compatible_rationalPoints
    Ω j k c D (s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ)
    (fun H K hHK => s.coverPoint_naturality
      (fiber (U.genericExtensionMorphism Ω)) ρ (homOfLE hHK))
    y hy hcompat (fun H K => ⟨s.intersection H K,
      show H.val ⊓ K.val ≤ H.val from inf_le_left,
      show H.val ⊓ K.val ≤ K.val from inf_le_right⟩)
  have hgeom : s.IsGeometricAt j Ω ρ z :=
    s.isGeometricAt_of_neighborhood_rationalPoints c j κ Ω hbase ρ hπ z
      (fun H => ⟨⟨y H, hy H⟩, hz H⟩)
  refine ⟨z, ?_, hgeom⟩
  let H : s.Neighborhood := ⟨⊤, le_top⟩
  let W := D.obj H
  let w := s.coverPoint (fiber (U.genericExtensionMorphism Ω)) ρ H
  refine ⟨W.hom ((a.val H).val (IsLocalRing.closedPoint k)), ?_⟩
  calc
    j (W.hom ((a.val H).val (IsLocalRing.closedPoint k))) =
        (connectedCoverGenericComposite W ≫ j).fromNormalization
          (y H (IsLocalRing.closedPoint k)) :=
      (congrArg (fun f => f ((a.val H).val (IsLocalRing.closedPoint k)))
        (connectedCoverCompactificationInclusion_comp j W)).symm
    _ = (connectedCoverGenericComposite W ≫ j).fromNormalization
        (connectedCoverAbsoluteNormalizationMap Ω j W w z) :=
      congrArg (connectedCoverGenericComposite W ≫ j).fromNormalization (hz H).symm
    _ = (U.genericExtensionMorphism Ω ≫ j).fromNormalization z :=
      congrArg (fun f => f z) (connectedCoverAbsoluteNormalizationMap_fromNormalization Ω j W w)

include hbase hπ in
/-- The original interior-section criterion uses uncompactified rational
points in all actual section neighborhoods. -/
theorem isInteriorGeometric_iff_openNeighborhood_rationalPoints :
    s.IsInteriorGeometric j Ω ρ ↔
      ∀ H : s.Neighborhood,
        Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
          ((s.openCoverDiagram (j ≫ c) (U.genericExtensionMorphism Ω) ρ).obj H).hom) :=
  ⟨s.openNeighborhood_rationalPoints_of_isInteriorGeometric c j κ Ω hbase ρ hπ,
    s.isInteriorGeometric_of_openNeighborhood_rationalPoints c j κ Ω hbase ρ hπ⟩

end Criterion

section NativeCriterion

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

local notation "π₀" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)

include hbase in
/-- The uncompactified rational-neighborhood criterion detects the original
interior first-cover decomposition families, without a supplied point match. -/
theorem exists_interiorFirstCoverPoint_iff_openNeighborhood_rationalPoints
    (s : ArithmeticSection (arithmeticFirstProjection π₀) (⊤ : OpenSubgroup Gal(κ/k))) :
    (∃ x : FirstCoverNormalizationPoint j Ω π₀,
      IsClosed ({firstCoverNormalizationBase j Ω π₀ x} : Set X) ∧
        firstCoverNormalizationBase j Ω π₀ x ∈ Set.range j ∧
          s.hom.toMonoidHom.range ≤
            MulAction.stabilizer (ArithmeticFirstQuotient (π₀).toMonoidHom.ker) x) ↔
      ∀ H : s.Neighborhood,
        Nonempty (SchemeHomOver (𝟙 (Spec (.of k)))
          ((s.openCoverDiagram (j ≫ c) (U.genericExtensionMorphism Ω)
            (arithmeticFirstMk (π₀).toMonoidHom.ker)).obj H).hom) := by
  have : CompactSpace (π₀).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker π₀
  have : TotallyDisconnectedSpace (ArithmeticFirstQuotient (π₀).toMonoidHom.ker) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel (π₀).toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed (π₀).toMonoidHom.ker)
  exact (s.isInteriorGeometric_iff_exists_firstCoverNormalizationPoint j Ω π₀).symm.trans
    (s.isInteriorGeometric_iff_openNeighborhood_rationalPoints c j κ Ω hbase
      (arithmeticFirstMk (π₀).toMonoidHom.ker) (fun γ => rfl))

end NativeCriterion

end AnabelianGeometry.FiniteField.ArithmeticSection
