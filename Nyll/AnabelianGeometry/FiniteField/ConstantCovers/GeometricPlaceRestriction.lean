module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricSourceField
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourcePlaces
public import Nyll.AnabelianGeometry.FiniteField.MarkedModels.OriginalGeometricPlaceRestriction
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison

/-! # Restriction, fibers and orders of geometric places -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section FixedOriginalGeometricRay

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

open AlgebraicCurve TopologicalSpace ProCGroups.ProC ProCGroups.Abelian

open AnabelianGeometry.ArithmeticIsomorphisms

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c]
  (j : X ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]
  (M : TameGenericMarking k κ (j ≫ c)) (sigma : Set ℕ)

local notation "Ω" => SeparableClosure X.functionField

local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)

local notation "WE" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale X)
  (pullback (j ≫ c)) (originalConstantFieldCover k E)

local notation "rE" => Limits.pullback.snd (Spec.algebraMap k E) (j ≫ c)

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)

local notation "KE" => Scheme.functionField ZE

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "x" => X.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ (j ≫ c) x

local notation "π" => tameArithmeticProjection k κ c j x

local notation "G" => nativeConstantCoverFixingGroup k κ E

local notation "I" => constantCoverTameEquivArithmeticPreimage k κ E c j Ω

local notation "g" => originalGeometricConstantCoverLift k κ E (j ≫ c)

local notation "p" => Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)

section FixedGeometricUnits

open AnabelianGeometry.WeightFiltration SchemeTheory FunctionField.RayClass

open EtaleFundamentalGroups.Inertia

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
  normalizationCommAlgGaloisAction

variable [IsAlgClosed κ] [GeometricallyIntegral c]

local notation "L" => Scheme.functionField Y

local notation "cbar" => Limits.pullback.fst (Spec.algebraMap k κ) c

local notation "jbar" => coefficientModelMap (Spec.algebraMap k κ) c j

local notation "q" => (jbar) ≫ (cbar)

local notation "m" => openSourceBoundaryModulus cE jE

/-- Restrict an original geometric place through the literal projection to
the actual native constant cover. The original geometric curve is fixed. -/
noncomputable def constantCoverGeometricPlaceRestrict :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    Place κ L → Place E KE := by
  intro coefficient
  let baseAlgebra : Algebra E L := ((algebraMap κ L).comp (algebraMap E κ)).toAlgebra
  let : Algebra E L := baseAlgebra
  let hdense : DenseRange g :=
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  let fieldAlgebra : Algebra KE L := (g).functionFieldAlgebraOfDenseRange hdense
  let : Algebra KE L := fieldAlgebra
  have hsq : IsPullback g (q) (jE ≫ cE) (Spec.algebraMap E κ) := by
    rw [originalGeometricOpen_structure, constantBaseChangeOpen_structure]
    exact originalGeometricConstantCoverLift_isPullback k κ E (j ≫ c)
  let baseTower : IsScalarTower E κ L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower E κ L := baseTower
  let fieldTower : IsScalarTower E KE L :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (functionFieldMap_constantPullback_commutes (jE ≫ cE) g (q) hsq hdense a).symm)
  let : IsScalarTower E KE L := fieldTower
  have fieldIntegral : Algebra.IsIntegral KE L :=
    (constantPullback_functionField_isIntegral_and_adjoin
      (jE ≫ cE) g (q) hsq hdense).1
  intro W
  let w : Place E L := @Place.forgetConstants E κ L inferInstance inferInstance inferInstance
    inferInstance inferInstance baseAlgebra baseTower W
  exact @Place.restrict E KE L inferInstance inferInstance inferInstance
    baseAlgebra fieldAlgebra w fieldIntegral coefficient fieldTower

omit [Finite k] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- The restriction keeps the actual original valuation-ring comap. -/
theorem constantCoverGeometricPlaceRestrict_toValuationSubring :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let hdense : DenseRange g :=
      (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
    ∀ W : Place κ L,
    (constantCoverGeometricPlaceRestrict k κ E c j W).toValuationSubring =
      W.toValuationSubring.comap ((g).denseFieldMap hdense) := by
  intro coefficient hdense W
  rfl

omit [Finite k] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Restricting a fixed original geometric place through two native stages
is the literal valuation-ring comap through the original covering-field map. -/
theorem constantCoverGeometricPlaceRestrict_inclusion
    (F : IntermediateField k κ) [FiniteDimensional k F]
    [IsAlgClosure F κ] [IsSepClosure F κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))] (hEF : E ≤ F) :
    let WF := (pullback (j ≫ c)).obj (originalConstantFieldCover k F)
    let cF := constantBaseChangeCompactificationStructure k F c
    let jF := constantBaseChangeOpen k F c j
    let r := constantIntermediatePullbackMap k κ E F hEF (j ≫ c)
    have _ : CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
      let W := FiniteEtale.mk r
      let : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
      exact isConnected_of_connectedSpace_left W
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F WF.left.functionField := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ W : Place κ L,
      (constantCoverGeometricPlaceRestrict k κ F c j W).toValuationSubring.comap
          (r.denseFieldMap
            (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r))) =
        (constantCoverGeometricPlaceRestrict k κ E c j W).toValuationSubring := by
  intro WF cF jF r connected coefficientE coefficientF W
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
  let gF := originalGeometricConstantCoverLift k κ F (j ≫ c)
  have hgF : DenseRange gF :=
    (originalGeometricConstantCoverLift_surjective k κ F (j ≫ c)).surj.denseRange
  have hgE : DenseRange g :=
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  have hr : DenseRange r :=
    finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r)
  have hcomp : (gF.denseFieldMap hgF).comp (r.denseFieldMap hr) =
      (g).denseFieldMap hgE := by
    exact constantCoverGeometricFunctionFieldMap_inclusion k κ E c j F hEF
  rw [constantCoverGeometricPlaceRestrict_toValuationSubring,
    constantCoverGeometricPlaceRestrict_toValuationSubring]
  ext a
  exact Iff.of_eq (congrArg (fun z : L => z ∈ W.toValuationSubring)
    (DFunLike.congr_fun hcomp a))

omit [Finite k] [IsSepClosure k κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Composing with the actual native cover recovers the original
arithmetic restriction of the same original geometric place. -/
theorem TameGenericMarking.constantCoverGeometricPlaceRestrict_comap_original :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ W : Place κ L,
    (constantCoverGeometricPlaceRestrict k κ E c j W).toValuationSubring.comap
        (Scheme.Hom.denseFieldMap rE (finiteEtale_hom_denseRange_of_isConnected WE)) =
      (TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W).toValuationSubring := by
  intro originalAlgebra coefficient W
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
  let hg : DenseRange g :=
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  let hp := TameGenericMarking.projection_denseRange k κ (j ≫ c) M
  have hcomp : ((g).denseFieldMap hg).comp
      (Scheme.Hom.denseFieldMap rE (finiteEtale_hom_denseRange_of_isConnected WE)) =
        (p).denseFieldMap hp := by
    exact TameGenericMarking.constantCoverGeometricFunctionFieldMap_original k κ E c j M
  rw [constantCoverGeometricPlaceRestrict_toValuationSubring,
    TameGenericMarking.originalGeometricPlaceRestrict_toValuationSubring]
  ext a
  exact Iff.of_eq (congrArg (fun z : L => z ∈ W.toValuationSubring)
    (DFunLike.congr_fun hcomp a))

omit [Finite k] [IsSepClosure k κ] [FiniteDimensional k E] [IsAlgClosure E κ]
  [IsSepClosure E κ] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsAlgClosed κ] in
include M in
/-- Boundary membership at every native stage is detected by the same
fixed original geometric boundary, through the actual restriction map. -/
theorem TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ W : Place κ L,
    constantCoverGeometricPlaceRestrict k κ E c j W ∈ openSourceBoundaryPlaces cE jE ↔
      W ∈ (originalGeometricOpenPairModel k κ c j).openBoundaryPlaces (jbar) := by
  intro coefficient W
  let : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
  let : Algebra X.functionField KE := finiteEtaleFunctionFieldAlgebra WE
  let : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
  have hsq : IsPullback rE (jE ≫ cE) (j ≫ c) (Spec.algebraMap k E) := by
    have hs := constantBaseChangeOpen_structure k E c j
    exact Eq.mpr (congrArg (fun t : ZE ⟶ Spec (.of E) =>
      IsPullback rE t (j ≫ c) (Spec.algebraMap k E)) hs)
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j ≫ c)).flip
  have : IsScalarTower k X.functionField KE :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (functionFieldMap_constantPullback_commutes (j ≫ c) rE (jE ≫ cE) hsq
        (finiteEtale_hom_denseRange_of_isConnected WE) a).symm)
  have : FiniteDimensional X.functionField KE :=
    finiteDimensional_functionField_of_finiteEtale_isConnected WE
  let v := constantCoverGeometricPlaceRestrict k κ E c j W
  have hv : (v.forgetConstants (K := k)).restrict X.functionField =
      TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W :=
    Place.ext (TameGenericMarking.constantCoverGeometricPlaceRestrict_comap_original
      k κ E c j M W)
  exact (constantCoverSource_original_boundary_restrict k κ E c j v).trans
    ((Iff.of_eq (congrArg (fun t : Place k X.functionField =>
      t ∈ openSourceBoundaryPlaces c j) hv)).trans
        (TameGenericMarking.originalGeometricPlaceRestrict_boundary_iff k κ c j M W))

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Every actual native-stage place has an original geometric place above
it. When the stage place is rational, that geometric place is unique. -/
theorem constantCoverGeometricPlaceRestrict_fiber :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ v : Place E KE, ∃ W : Place κ L,
      constantCoverGeometricPlaceRestrict k κ E c j W = v ∧
      (v.IsRational → ∀ W' : Place κ L,
        constantCoverGeometricPlaceRestrict k κ E c j W' = v → W' = W) := by
  intro finiteE coefficient v
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
  let baseAlgebra : Algebra E L := ((algebraMap κ L).comp (algebraMap E κ)).toAlgebra
  let hdense : DenseRange g :=
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  let fieldAlgebra : Algebra KE L := (g).functionFieldAlgebraOfDenseRange hdense
  have hsq : IsPullback g (q) (jE ≫ cE) (Spec.algebraMap E κ) := by
    rw [originalGeometricOpen_structure, constantBaseChangeOpen_structure]
    exact originalGeometricConstantCoverLift_isPullback k κ E (j ≫ c)
  let baseTower : IsScalarTower E κ L := IsScalarTower.of_algebraMap_eq' rfl
  let fieldTower : IsScalarTower E KE L :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (functionFieldMap_constantPullback_commutes (jE ≫ cE) g (q) hsq hdense a).symm)
  have hgen := constantPullback_functionField_isIntegral_and_adjoin
    (jE ≫ cE) g (q) hsq hdense
  have : Algebra.IsIntegral KE L := hgen.1
  have : GeometricallyConnected (jE ≫ cE) := by
    rw [constantBaseChangeOpen_structure]
    exact MorphismProperty.pullback_fst
      (P := (show MorphismProperty Scheme from @GeometricallyConnected))
      (originalConstantFieldCover k E).hom (j ≫ c) inferInstance
  have : GeometricallyIntegral (jE ≫ cE) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (jE ≫ cE)
  let pE := Scheme.fromSpecStalk ZE (genericPoint ZE)
  have hpE : pE ≫ (jE ≫ cE) = Spec.map (CommRingCat.ofHom (algebraMap E KE)) :=
    fromSpecStalk_genericPoint_comp_base (jE ≫ cE)
  have hconst : ∀ a : KE, IsAlgebraic E a → a ∈ (algebraMap E KE).range :=
    GeometricallyIntegral.genericFieldSource_fullConstants (jE ≫ cE) pE hpE
  obtain ⟨W, hW⟩ := @Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
    E κ KE L inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance baseAlgebra baseTower coefficient fieldAlgebra fieldTower
    inferInstance inferInstance hgen.1 hgen.2 hconst
    KE inferInstance inferInstance fieldAlgebra inferInstance coefficient fieldTower hgen.1 v
  have hW' : constantCoverGeometricPlaceRestrict k κ E c j W = v :=
    Place.ext ((constantCoverGeometricPlaceRestrict_toValuationSubring k κ E c j W).trans
      (congrArg Place.toValuationSubring hW))
  refine ⟨W, hW', ?_⟩
  intro hrat W' hv'
  exact @Place.eq_of_comap_toValuationSubring_eq_of_isRational
    E κ KE L inferInstance inferInstance inferInstance inferInstance
    coefficient inferInstance inferInstance fieldAlgebra baseAlgebra baseTower fieldTower
    (constantPullback_adjoin_functionFieldMap κ (jE ≫ cE) g (q) hsq hdense) v hrat W' W
    ((constantCoverGeometricPlaceRestrict_toValuationSubring k κ E c j W').symm.trans
      (congrArg Place.toValuationSubring hv'))
    (congrArg Place.toValuationSubring hW)

omit [Finite k] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Every normalized geometric order equals the order of the actual
finite constant-cover function at its literal restricted place. -/
theorem constantCoverGeometricFunctionFieldMap_order :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ (W : Place κ L) (a : KE),
      W.ord (constantCoverGeometricFunctionFieldMap k κ E c j a) =
        (constantCoverGeometricPlaceRestrict k κ E c j W).ord a := by
  intro coefficient W a
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
  let baseAlgebra : Algebra E L := ((algebraMap κ L).comp (algebraMap E κ)).toAlgebra
  let fieldAlgebra : Algebra KE L := (constantCoverGeometricFunctionFieldMap k κ E c j).toAlgebra
  let baseTower : IsScalarTower E κ L := IsScalarTower.of_algebraMap_eq' rfl
  let fieldTower : IsScalarTower E KE L := IsScalarTower.of_algebraMap_eq fun b =>
    (DFunLike.congr_fun (constantCoverGeometricFunctionFieldMap_coefficient k κ E c j) b).symm
  have hsq : IsPullback (g) (q) (jE ≫ cE) (Spec.algebraMap E κ) := by
    rw [originalGeometricOpen_structure, constantBaseChangeOpen_structure]
    exact originalGeometricConstantCoverLift_isPullback k κ E (j ≫ c)
  have hgen := constantPullback_functionField_isIntegral_and_adjoin
    (jE ≫ cE) (g) (q) hsq
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  exact @Place.ord_algebraMap_eq_ord_of_comap_eq_of_isSeparable_of_adjoin_eq_top
    E κ KE L inferInstance inferInstance inferInstance inferInstance
    inferInstance coefficient fieldAlgebra inferInstance baseAlgebra baseTower fieldTower
    inferInstance inferInstance hgen.2 (constantCoverGeometricPlaceRestrict k κ E c j W) W
    (constantCoverGeometricPlaceRestrict_toValuationSubring k κ E c j W).symm a

omit [Finite k] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Residue value one is preserved and reflected by the same actual
finite constant-cover field embedding. -/
theorem constantCoverGeometricFunctionFieldMap_hasValue_one :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ (W : Place κ L) (a : KE),
      W.HasValue (constantCoverGeometricFunctionFieldMap k κ E c j a) 1 ↔
        (constantCoverGeometricPlaceRestrict k κ E c j W).HasValue a 1 := by
  intro coefficient W a
  let β := constantCoverGeometricFunctionFieldMap k κ E c j
  let v := constantCoverGeometricPlaceRestrict k κ E c j W
  have hm : β a ∈ W.toValuationSubring ↔ a ∈ v.toValuationSubring := by
    rw [constantCoverGeometricPlaceRestrict_toValuationSubring]
    exact Iff.rfl
  have heq : β a = 1 ↔ a = 1 := by
    rw [← map_one β, β.injective.eq_iff]
  have hord : W.ord (β a - 1) = v.ord (a - 1) := by
    rw [← map_one β, ← map_sub]
    exact constantCoverGeometricFunctionFieldMap_order k κ E c j W (a - 1)
  rw [Place.hasValue_iff_mem_and_eq_or_ord_sub_pos,
    Place.hasValue_iff_mem_and_eq_or_ord_sub_pos, map_one, map_one, hm, heq, hord]

omit [IsSepClosure k κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Dividing the original residue degree is enough to make an actual
geometric place rational at the specified native finite constant stage. -/
theorem TameGenericMarking.constantCoverGeometricPlaceRestrict_isRational_of_degree_dvd :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ (W : Place κ L),
      (TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W).deg ∣
        Module.finrank k E →
      (constantCoverGeometricPlaceRestrict k κ E c j W).IsRational := by
  intro originalCoefficient coefficient W hdegree
  let : Algebra X.functionField KE := finiteEtaleFunctionFieldAlgebra WE
  let : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
  have hsq : IsPullback rE (jE ≫ cE) (j ≫ c) (Spec.algebraMap k E) := by
    have hs := constantBaseChangeOpen_structure k E c j
    exact Eq.mpr (congrArg (fun t : ZE ⟶ Spec (.of E) =>
      IsPullback rE t (j ≫ c) (Spec.algebraMap k E)) hs)
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j ≫ c)).flip
  have : IsScalarTower k X.functionField KE :=
    IsScalarTower.of_algebraMap_eq (fun a =>
      (functionFieldMap_constantPullback_commutes (j ≫ c) rE (jE ≫ cE) hsq
        (finiteEtale_hom_denseRange_of_isConnected WE) a).symm)
  have : FiniteDimensional X.functionField KE :=
    finiteDimensional_functionField_of_finiteEtale_isConnected WE
  have hplace : ((constantCoverGeometricPlaceRestrict k κ E c j W).forgetConstants
      (K := k)).restrict X.functionField =
      TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W := by
    apply Place.ext
    exact TameGenericMarking.constantCoverGeometricPlaceRestrict_comap_original k κ E c j M W
  apply constantCoverSource_place_isRational_of_original_degree_dvd k κ E c j
    (constantCoverGeometricPlaceRestrict k κ E c j W)
  rw [hplace]
  exact hdegree

end FixedGeometricUnits

end FixedOriginalGeometricRay

end EtaleFundamentalGroups.Tame
