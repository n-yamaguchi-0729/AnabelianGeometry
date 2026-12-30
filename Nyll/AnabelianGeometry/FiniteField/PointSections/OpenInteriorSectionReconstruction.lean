/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.InteriorSectionReconstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.AnabelianGeometry.FiniteField.PointSections.OpenGeometricSectionReconstruction
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# Interior sections over every original open constant subgroup

The chosen arithmetic domain determines its actual finite fixed field.
The same marked mixed isomorphism induces the native marking on those
constant covers. Their original affine opens and the proved open-point
criterion preserve interior geometricity there. The actual constant-cover
point and section comparisons return this assertion to the original curves.
-/

@[expose] public section

universe uGeom uField₁ uField₂

noncomputable section

open AlgebraicGeometry CategoryTheory Limits AlgebraicCurve TopologicalSpace
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups NeronModelInfra
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

attribute [local instance] CurveModel.isNormalIntegral

variable (k κ : Type uGeom) [Field k] [Finite k] [Field κ] [IsAlgClosed κ]
  [Algebra k κ] [IsSepClosure k κ]
  {F₁ : Type uField₁} {F₂ : Type uField₂} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
  (M₁ : CurveModel k F₁) (M₂ : CurveModel k F₂)
  {U₁ U₂ : Scheme.{uGeom}}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsAffine U₁] [QuasiSeparatedSpace U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  [IsAffine U₂] [QuasiSeparatedSpace U₂]
  (j₁ : U₁ ⟶ M₁.C) (j₂ : U₂ ⟶ M₂.C)
  [IsOpenImmersion j₁] [QuasiCompact j₁] [QuasiSeparated j₁]
  [IsOpenImmersion j₂] [QuasiCompact j₂] [QuasiSeparated j₂]
  {Ω₁ Ω₂ : Type uGeom} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
    (j₁ ≫ M₁.toBase))]
  [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ)))
    (j₂ ≫ M₂.toBase))]

local notation "f₁" => (j₁ ≫ M₁.toBase)
local notation "f₂" => (j₂ ≫ M₂.toBase)
local notation "g₁" => U₁.genericExtensionMorphism Ω₁
local notation "g₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ g₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ g₂

/-- Construct the coefficient embeddings from the native structural maps
before applying the full-section comparison. -/
theorem isInteriorGeometric_transport_iff_of_markedSigma_full
    (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
    (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ x, arithmeticProjection sigma π₂ (e x) = arithmeticProjection sigma π₁ x)
    (s : ArithmeticSection (arithmeticFirstProjection π₁) (⊤ : OpenSubgroup Gal(κ/k))) :
    s.IsInteriorGeometric j₁ Ω₁ (arithmeticFirstMk (π₁).toMonoidHom.ker) ↔
      (s.transport (firstEquivOfMarked sigma π₁ π₂ e he)
        (firstEquivOfMarked_over_base sigma π₁ π₂ e he)).IsInteriorGeometric j₂ Ω₂
          (arithmeticFirstMk (π₂).toMonoidHom.ker) := by
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  let : Algebra k U₁.functionField := stalkAlgebra f₁ (genericPoint U₁)
  let : Algebra k U₂.functionField := stalkAlgebra f₂ (genericPoint U₂)
  let : Algebra k Ω₁ :=
    ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
  let : Algebra k Ω₂ :=
    ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
  have : IsScalarTower k U₁.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k U₂.functionField Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨a₁, xi₁, h₁X, h₁κ⟩ := exists_genericPoint_geometricBaseChange k κ Ω₁ f₁
  obtain ⟨a₂, xi₂, h₂X, h₂κ⟩ := exists_genericPoint_geometricBaseChange k κ Ω₂ f₂
  let : Algebra κ Ω₁ := a₁.toRingHom.toAlgebra
  let : Algebra κ Ω₂ := a₂.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω₁ := IsScalarTower.of_algebraMap_eq' a₁.comp_algebraMap.symm
  have : IsScalarTower k κ Ω₂ := IsScalarTower.of_algebraMap_eq' a₂.comp_algebraMap.symm
  have hbase₁ : U₁.fromSpecStalk (genericPoint U₁) ≫ f₁ =
      Spec.map (CommRingCat.ofHom (algebraMap k U₁.functionField)) :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f₁ (genericPoint U₁)
  have hbase₂ : U₂.fromSpecStalk (genericPoint U₂) ≫ f₂ =
      Spec.map (CommRingCat.ofHom (algebraMap k U₂.functionField)) :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f₂ (genericPoint U₂)
  exact isInteriorGeometric_transport_iff_of_markedSigma k κ M₁ M₂ j₁ j₂
    xi₁ xi₂ h₁X h₁κ h₂X h₂κ sigma p hpSigma q hpq e he s hbase₁ hbase₂

/-- The original marked mixed quotient preserves interior geometricity of
sections over every open constant subgroup. The finite fixed field, actual
affine constant covers and full-section comparisons are constructed from the
same marking, without a supplied interior-family correspondence. -/
theorem isInteriorGeometric_transport_iff_of_markedSigma_openSubgroup
    (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
    (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ x, arithmeticProjection sigma π₂ (e x) = arithmeticProjection sigma π₁ x)
    (G : OpenSubgroup Gal(κ/k))
    (s : ArithmeticSection (arithmeticFirstProjection π₁) G) :
    s.IsInteriorGeometric j₁ Ω₁ (arithmeticFirstMk (π₁).toMonoidHom.ker) ↔
      (s.transport (firstEquivOfMarked sigma π₁ π₂ e he)
        (firstEquivOfMarked_over_base sigma π₁ π₂ e he)).IsInteriorGeometric j₂ Ω₂
          (arithmeticFirstMk (π₂).toMonoidHom.ker) := by
  obtain ⟨E, hfin, hfix, a, ha⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply G
  have : FiniteDimensional k E := hfin
  have : Finite E := Module.finite_of_finite k
  have : CharP E q := charP_of_injective_algebraMap (algebraMap k E).injective q
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsAlgClosure E κ := ⟨inferInstance, inferInstance⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  have : GeometricallyIntegral f₁ :=
    curveModel_open_geometricallyIntegral_of_connected_baseChange M₁ j₁ κ
  have := AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible f₁
  have : GeometricallyIntegral f₂ :=
    curveModel_open_geometricallyIntegral_of_connected_baseChange M₂ j₂ κ
  have := AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible f₂
  have : GeometricallyIntegral M₁.toBase :=
    curveModel_geometricallyIntegral_of_open_connected_baseChange M₁ j₁ κ
  have := AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible M₁.toBase
  have : GeometricallyIntegral M₂.toBase :=
    curveModel_geometricallyIntegral_of_open_connected_baseChange M₂ j₂ κ
  have := AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible M₂.toBase
  let W₁ := (AlgebraicGeometry.FiniteEtale.pullback f₁).obj (originalConstantFieldCover k E)
  let W₂ := (AlgebraicGeometry.FiniteEtale.pullback f₂).obj (originalConstantFieldCover k E)
  have : IsConnected W₁ := inferInstanceAs
    (IsConnected ((AlgebraicGeometry.FiniteEtale.pullback f₁).obj (originalConstantFieldCover k E)))
  have : IsConnected W₂ := inferInstanceAs
    (IsConnected ((AlgebraicGeometry.FiniteEtale.pullback f₂).obj (originalConstantFieldCover k E)))
  have : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
  have : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
  have : IsNormalIntegral W₁.left := isNormalIntegral_left_of_isConnected_finiteEtale W₁
  have : IsNormalIntegral W₂.left := isNormalIntegral_left_of_isConnected_finiteEtale W₂
  have : IsLocallyNoetherian W₁.left := isLocallyNoetherian_left_finiteEtale W₁
  have : IsLocallyNoetherian W₂.left := isLocallyNoetherian_left_finiteEtale W₂
  have : CompactSpace ((Functor.fromPUnit U₁).obj W₁.right) := inferInstanceAs (CompactSpace U₁)
  have : CompactSpace ((Functor.fromPUnit U₂).obj W₂.right) := inferInstanceAs (CompactSpace U₂)
  have : QuasiSeparatedSpace ((Functor.fromPUnit U₁).obj W₁.right) :=
    inferInstanceAs (QuasiSeparatedSpace U₁)
  have : QuasiSeparatedSpace ((Functor.fromPUnit U₂).obj W₂.right) :=
    inferInstanceAs (QuasiSeparatedSpace U₂)
  have : IsAffine ((Functor.fromPUnit U₁).obj W₁.right) := inferInstanceAs (IsAffine U₁)
  have : IsAffine ((Functor.fromPUnit U₂).obj W₂.right) := inferInstanceAs (IsAffine U₂)
  have : IsAffine W₁.left := isAffine_of_isAffineHom W₁.hom
  have : IsAffine W₂.left := isAffine_of_isAffineHom W₂.hom
  have : IsSeparated W₁.hom :=
    @IsSeparated.of_isAffineHom _ _ W₁.hom
      (show IsFiniteEtale W₁.hom from W₁.prop).toIsFinite.toIsAffineHom
  have : IsSeparated W₂.hom :=
    @IsSeparated.of_isAffineHom _ _ W₂.hom
      (show IsFiniteEtale W₂.hom from W₂.prop).toIsFinite.toIsAffineHom
  have : QuasiSeparated W₁.hom := IsSeparated.instQuasiSeparated W₁.hom
  have : QuasiSeparated W₂.hom := IsSeparated.instQuasiSeparated W₂.hom
  have : QuasiSeparatedSpace W₁.left := quasiSeparatedSpace_of_quasiSeparated W₁.hom
  have : QuasiSeparatedSpace W₂.left := quasiSeparatedSpace_of_quasiSeparated W₂.hom
  let cE₁ := constantBaseChangeCompactificationStructure k E M₁.toBase
  let cE₂ := constantBaseChangeCompactificationStructure k E M₂.toBase
  have : IsIntegral (constantBaseChangeCompactification k E M₁.toBase) :=
    constantCoverModel_isIntegral M₁ j₁ κ E
  have : IsIntegral (constantBaseChangeCompactification k E M₂.toBase) :=
    constantCoverModel_isIntegral M₂ j₂ κ E
  let : Algebra E (constantBaseChangeCompactification k E M₁.toBase).functionField :=
    (baseToFunctionField cE₁).toAlgebra
  let : Algebra E (constantBaseChangeCompactification k E M₂.toBase).functionField :=
    (baseToFunctionField cE₂).toAlgebra
  let ME₁ := constantCoverCurveModel M₁ j₁ κ E
  let ME₂ := constantCoverCurveModel M₂ j₂ κ E
  let jE₁ : W₁.left ⟶ ME₁.C := constantBaseChangeOpen k E M₁.toBase j₁
  let jE₂ : W₂.left ⟶ ME₂.C := constantBaseChangeOpen k E M₂.toBase j₂
  have : IsOpenImmersion jE₁ :=
    inferInstanceAs (IsOpenImmersion (constantBaseChangeOpen k E M₁.toBase j₁))
  have : IsOpenImmersion jE₂ :=
    inferInstanceAs (IsOpenImmersion (constantBaseChangeOpen k E M₂.toBase j₂))
  have : QuasiCompact jE₁ :=
    inferInstanceAs (QuasiCompact (constantBaseChangeOpen k E M₁.toBase j₁))
  have : QuasiCompact jE₂ :=
    inferInstanceAs (QuasiCompact (constantBaseChangeOpen k E M₂.toBase j₂))
  have : QuasiSeparated jE₁ :=
    inferInstanceAs (QuasiSeparated (constantBaseChangeOpen k E M₁.toBase j₁))
  have : QuasiSeparated jE₂ :=
    inferInstanceAs (QuasiSeparated (constantBaseChangeOpen k E M₂.toBase j₂))
  let fE₁ := Limits.pullback.fst (originalConstantFieldCover k E).hom f₁
  let fE₂ := Limits.pullback.fst (originalConstantFieldCover k E).hom f₂
  have hstruct₁ : jE₁ ≫ ME₁.toBase = fE₁ :=
    constantBaseChangeOpen_structure k E M₁.toBase j₁
  have hstruct₂ : jE₂ ≫ ME₂.toBase = fE₂ :=
    constantBaseChangeOpen_structure k E M₂.toBase j₂
  have : ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (jE₁ ≫ ME₁.toBase)) :=
    hstruct₁.symm ▸ constantCoverOpen_geometric_connected M₁ j₁ κ E
  have : ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap E κ)))
      (jE₂ ≫ ME₂.toBase)) :=
    hstruct₂.symm ▸ constantCoverOpen_geometric_connected M₂ j₂ κ E
  let : Algebra W₁.left.functionField Ω₁ :=
    ArithmeticSection.constantCoverGenericFieldAlgebra k κ Ω₁ f₁ E
  let : Algebra W₂.left.functionField Ω₂ :=
    ArithmeticSection.constantCoverGenericFieldAlgebra k κ Ω₂ f₂ E
  have : IsSepClosure W₁.left.functionField Ω₁ :=
    ArithmeticSection.constantCover_isSepClosure k κ Ω₁ f₁ E
  have : IsSepClosure W₂.left.functionField Ω₂ :=
    ArithmeticSection.constantCover_isSepClosure k κ Ω₂ f₂ E
  let t := s.transport (firstEquivOfMarked sigma π₁ π₂ e he)
    (firstEquivOfMarked_over_base sigma π₁ π₂ e he)
  let sE₁ := ArithmeticSection.constantCoverGenericSection k κ Ω₁ M₁.toBase j₁
    E G hfix a ha s
  let sE₂ := ArithmeticSection.constantCoverGenericSection k κ Ω₂ M₂.toBase j₂
    E G hfix a ha t
  let πE₁ := arithmeticFundamentalGroupHom E κ fE₁ (W₁.left.genericExtensionMorphism Ω₁)
  let πE₂ := arithmeticFundamentalGroupHom E κ fE₂ (W₂.left.genericExtensionMorphism Ω₂)
  have : T1Space Gal(κ/E) := @T2Space.t1Space _ (krullTopology E κ)
    (krullTopology_t2 (K := E) (L := κ))
  have : CompactSpace πE₁.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₁
  have : CompactSpace πE₂.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₂
  obtain ⟨eE, heE, hsections⟩ := constant_cover_native_marking_and_sections
    k κ M₁ M₂ j₁ j₂ E G hfix a ha sigma e he s
  have hfull := isInteriorGeometric_transport_iff_of_markedSigma_full E κ ME₁ ME₂ jE₁ jE₂
    sigma p hpSigma q hpq (Ω₁ := Ω₁) (Ω₂ := Ω₂)
  rw [hstruct₁, hstruct₂] at hfull
  have hcomparison := hfull eE heE sE₁
  have hsections' : sE₁.transport
      (firstEquivOfMarked sigma
        πE₁
        πE₂ eE heE)
      (firstEquivOfMarked_over_base sigma
        πE₁
        πE₂
        eE heE) = sE₂ := hsections
  have hgeometric := congrArg
    (fun s' : ArithmeticSection
        (arithmeticFirstProjection
          πE₂)
        (⊤ : OpenSubgroup Gal(κ/E)) =>
      s'.IsInteriorGeometric jE₂ Ω₂ (arithmeticFirstMk
        πE₂.toMonoidHom.ker)) hsections'
  have hsource := ArithmeticSection.isInteriorGeometric_iff_canonicalConstantCover
    k κ Ω₁ M₁.toBase j₁ E G hfix a ha s
  have htarget := ArithmeticSection.isInteriorGeometric_iff_canonicalConstantCover
    k κ Ω₂ M₂.toBase j₂ E G hfix a ha t
  exact hsource.trans (hcomparison.trans ((iff_of_eq hgeometric).trans htarget.symm))

end AnabelianGeometry.FiniteField
