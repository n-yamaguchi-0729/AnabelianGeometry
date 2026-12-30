module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.RationalGeometricPlaceLifts
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeometricRayTransfer
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteSemilocalRaySupport
public import Nyll.GaloisCohomology.Topology.CofinalConstantFields

/-! # Geometric semilocal units and joint detection by ray projections -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

section FixedOriginalGeometricRay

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

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)

local notation "KE" => Scheme.functionField ZE

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "x" => X.genericExtensionMorphism Ω

local notation "xE" => arithmeticConstantFieldLift k E κ (j ≫ c) x

local notation "π" => tameArithmeticProjection k κ c j x

local notation "g" => originalGeometricConstantCoverLift k κ E (j ≫ c)

local notation "p" => Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)

section FixedGeometricUnits

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension
  Inertia.smoothOpenCurve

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

include M in
/-- Original finite-stage semilocal units embed into the semilocal units
of the fixed geometric field. The map retains the literal function value. -/
noncomputable def TameGenericMarking.constantCoverGeometricSemilocalUnitsMap :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ S : Finset (Place E KE),
      semilocalUnitsWithDivisorSupport m S →*
        semilocalUnits ((originalGeometricOpenPairModel k κ c j).openBoundaryPlaces
          (coefficientModelMap (Spec.algebraMap k κ) c j)) := by
  intro coefficient S
  exact ((Units.map (constantCoverGeometricFunctionFieldMap k κ E c j)).comp
    (semilocalUnitsWithDivisorSupport m S).subtype).codRestrict _ (by
      intro a W hW
      have hv := (TameGenericMarking.constantCoverGeometricPlaceRestrict_boundary_iff
        k κ E c j M W).mpr hW
      have hsupport : constantCoverGeometricPlaceRestrict k κ E c j W ∈ (m).support := by
        apply Finsupp.mem_support_iff.mpr
        intro hz
        exact (openSourceBoundaryModulus_eq_zero_iff cE jE _).mp hz hv
      change W.ord (constantCoverGeometricFunctionFieldMap k κ E c j (a.val : KE)) = 0
      rw [constantCoverGeometricFunctionFieldMap_order]
      exact a.property.1 _ hsupport)

omit [Finite k] [FiniteDimensional k E] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X] [IsAlgClosed κ] in
/-- The geometric semilocal-unit embedding has the actual field-map value. -/
theorem TameGenericMarking.constantCoverGeometricSemilocalUnitsMap_coe :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ (S : Finset (Place E KE)) (a : semilocalUnitsWithDivisorSupport m S),
      (TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ E c j M S a).val =
        Units.map (constantCoverGeometricFunctionFieldMap k κ E c j) a.val := by
  intro coefficient S a
  rfl

omit [Finite k] [FiniteDimensional k E] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X] [IsAlgClosed κ] in
/-- The geometric semilocal-unit embedding is injective because the
original function-field map is injective. -/
theorem TameGenericMarking.constantCoverGeometricSemilocalUnitsMap_injective :
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ S : Finset (Place E KE),
      Function.Injective
        (TameGenericMarking.constantCoverGeometricSemilocalUnitsMap k κ E c j M S) := by
  intro coefficient S a b h
  apply Subtype.ext
  apply Units.ext
  apply (constantCoverGeometricFunctionFieldMap k κ E c j).injective
  exact congrArg (fun z => (z.val : L)) h

omit [IsSepClosed κ] [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Rationality of the restricted geometric place persists on every
larger actual finite constant cover. -/
theorem constantCoverGeometricPlaceRestrict_isRational_mono
    (F : IntermediateField k κ) [FiniteDimensional k F]
    [IsAlgClosure F κ] [IsSepClosure F κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))] (hEF : E ≤ F) :
    have _ : Finite E := Module.finite_of_finite k
    have _ : Finite F := Module.finite_of_finite k
    let WF := (pullback (j ≫ c)).obj (originalConstantFieldCover k F)
    let cF := constantBaseChangeCompactificationStructure k F c
    let jF := constantBaseChangeOpen k F c j
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F WF.left.functionField := (baseToFunctionField (jF ≫ cF)).toAlgebra
    ∀ W : Place κ L,
      (constantCoverGeometricPlaceRestrict k κ E c j W).IsRational →
        (constantCoverGeometricPlaceRestrict k κ F c j W).IsRational := by
  intro finiteE finiteF WF cF jF coefficientE coefficientF W hW
  let r := constantIntermediatePullbackMap k κ E F hEF (j ≫ c)
  have : CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
    let W := FiniteEtale.mk r
    let : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
    exact isConnected_of_connectedSpace_left W
  let : Algebra E F := (IntermediateField.inclusion hEF).toAlgebra
  let : Algebra KE WF.left.functionField := finiteEtaleFunctionFieldAlgebra (FiniteEtale.mk r)
  let : Algebra E WF.left.functionField :=
    ((algebraMap F WF.left.functionField).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F WF.left.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower E KE WF.left.functionField :=
    constantCoverSource_coefficientTower k κ E F hEF c j
  have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : FiniteDimensional E F := FiniteDimensional.right k E F
  have : FiniteDimensional KE WF.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
  obtain ⟨v, hv, _⟩ := constantCoverSource_existsUnique_rationalPlace_above
    k κ E F hEF c j (constantCoverGeometricPlaceRestrict k κ E c j W) hW
  obtain ⟨W', hW', _⟩ := constantCoverGeometricPlaceRestrict_fiber k κ F c j v
  have hrestrict : constantCoverGeometricPlaceRestrict k κ E c j W' =
      constantCoverGeometricPlaceRestrict k κ E c j W := by
    apply Place.ext
    calc
      (constantCoverGeometricPlaceRestrict k κ E c j W').toValuationSubring =
          (constantCoverGeometricPlaceRestrict k κ F c j W').toValuationSubring.comap
            (r.denseFieldMap
              (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r))) :=
        (constantCoverGeometricPlaceRestrict_inclusion k κ E c j F hEF W').symm
      _ = v.toValuationSubring.comap
          (r.denseFieldMap
            (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r))) :=
        congrArg (fun z : Place F WF.left.functionField =>
          z.toValuationSubring.comap (r.denseFieldMap
            (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r)))) hW'
      _ = (constantCoverGeometricPlaceRestrict k κ E c j W).toValuationSubring :=
        congrArg Place.toValuationSubring hv.1
  have hWW : W' = W :=
    (constantCoverRationalGeometricPlaceLift_eq k κ E c j
      ⟨constantCoverGeometricPlaceRestrict k κ E c j W, hW⟩ W' hrestrict).symm.trans
      (constantCoverRationalGeometricPlaceLift_eq k κ E c j
        ⟨constantCoverGeometricPlaceRestrict k κ E c j W, hW⟩ W rfl)
  rw [← hWW, hW']
  exact hv.2

omit [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))] [IsIntegral C]
  [IsNormalIntegral C] [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [IsProper c] [GeometricallyConnected c] in
include M in
/-- Every geometric place is rational at some actual finite constant
stage beyond the prescribed original stage. -/
theorem TameGenericMarking.exists_constantCover_rationalPlace
    (W : Place κ L) :
    ∃ (F : IntermediateField k κ) (hF : FiniteDimensional k F),
      have _ : FiniteDimensional k F := hF
      have _ : IsAlgClosure F κ :=
        ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
      have _ : IsSepClosure F κ :=
        ⟨IsSepClosure.sep_closed k,
          Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
      have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
        constantField_specMap_isFiniteEtale k F
      let WF := (pullback (j ≫ c)).obj (originalConstantFieldCover k F)
      let cF := constantBaseChangeCompactificationStructure k F c
      let jF := constantBaseChangeOpen k F c j
      let _ : Algebra F WF.left.functionField := (baseToFunctionField (jF ≫ cF)).toAlgebra
      E ≤ F ∧ (constantCoverGeometricPlaceRestrict k κ F c j W).IsRational := by
  let : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
  have : IsCurveOver k X.functionField :=
    CurveModel.genericFieldSource_isCurveOver (j ≫ c)
      (X.fromSpecStalk (genericPoint X)) (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  let v := TameGenericMarking.originalGeometricPlaceRestrict k κ c j M W
  have : Module.Finite k v.ResidueField := IsCurveOver.finiteResidue v
  let n := Module.finrank k E * v.deg
  have hn : 0 < n := Nat.mul_pos (Module.finrank_pos (R := k) (M := E))
    (Module.finrank_pos (R := k) (M := v.ResidueField))
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let F := (FunctionField.finiteConstantsInClosure k κ n).toIntermediateField
  refine ⟨F, inferInstance, ?_⟩
  intro finiteF closureF separableF etaleF WF cF jF coefficientF
  refine ⟨FunctionField.le_finiteConstantsInClosure_of_finrank_dvd
    k κ E n ⟨v.deg, rfl⟩, ?_⟩
  apply TameGenericMarking.constantCoverGeometricPlaceRestrict_isRational_of_degree_dvd
    k κ F c j M W
  rw [FunctionField.finrank_finiteConstantsInClosure]
  exact ⟨Module.finrank k E, Nat.mul_comm _ _⟩

omit [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]
  [GeometricallyIntegral c] in
/-- Equality at one native ray quotient detects equality in the abelianization
of its actual arithmetic preimage. -/
private theorem preimage_eq_of_geometricRayProjection_eq
    (a b : AbelianProSigmaQuotient Set.univ (π).toMonoidHom.ker) :
    have _ : Finite E := Module.finite_of_finite k
    have _ : IsAlgClosure E κ :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
    have _ : IsSepClosure E κ :=
      ⟨IsSepClosure.sep_closed k,
        Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
    have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
      constantField_specMap_isFiniteEtale k E
    let W := CategoryTheory.Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k E)
    let cStage := constantBaseChangeCompactificationStructure k E c
    let jStage := constantBaseChangeOpen k E c j
    let _ : Algebra E W.left.functionField := (baseToFunctionField (jStage ≫ cStage)).toAlgebra
    let point := W.left.fromSpecStalk (genericPoint W.left)
    have hp : point ≫ (jStage ≫ cStage) =
        Spec.map (CommRingCat.ofHom (algebraMap E W.left.functionField)) :=
      fromSpecStalk_genericPoint_comp_base (jStage ≫ cStage)
    let A := CurveModel.genericFieldSourceRatFuncAlgebra (jStage ≫ cStage) point hp
    let _ : Algebra (RatFunc E) W.left.functionField := A.val
    have _ : IsScalarTower E (RatFunc E) W.left.functionField := A.property.1
    have _ : FunctionField E W.left.functionField := A.property.2.1
    have _ : HasPrincipalDivisors E W.left.functionField :=
      CurveModel.genericFieldSource_hasPrincipalDivisors (jStage ≫ cStage) point hp
    constantCoverGeometricRayProjection k κ E c j Ω sigma a =
      constantCoverGeometricRayProjection k κ E c j Ω sigma b →
    MixedAbelianProSigma.TwoPrimeSet.outerUnivGeometricToPreimageAbelianization
        sigma π (nativeConstantCoverFixingGroup k κ E) a =
      MixedAbelianProSigma.TwoPrimeSet.outerUnivGeometricToPreimageAbelianization
        sigma π (nativeConstantCoverFixingGroup k κ E) b := by
  intro finiteE closureE separableE etaleE W cStage jStage coefficient point hp A
    rational tower functionField principal h
  have ha := constantCoverGeometricRayProjection_preimage k κ E c j Ω sigma a
  have hb := constantCoverGeometricRayProjection_preimage k κ E c j Ω sigma b
  have heq := congrArg (fun z => TopologicalAbelianization.congr
    (constantCoverTameEquivArithmeticPreimage k κ E c j Ω)
      (constantCoverRayTameAbelianEquiv k κ E c j Ω z)) h
  exact ha.symm.trans (heq.trans hb)

omit [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [CompactSpace X] [QuasiSeparatedSpace X]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]
  [GeometricallyIntegral c] in
/-- The native ray quotients over all finite constants beyond an initial
field jointly detect the full original geometric abelian class. Every
stage uses its literal generic field presentation and selected point. -/
theorem constantCoverGeometricRayProjection_jointly_injective
    (a b : AbelianProSigmaQuotient Set.univ (π).toMonoidHom.ker)
    (hab : ∀ (F : IntermediateField k κ) [FiniteDimensional k F], E ≤ F →
      have _ : Finite F := Module.finite_of_finite k
      have _ : IsAlgClosure F κ :=
        ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
      have _ : IsSepClosure F κ :=
        ⟨IsSepClosure.sep_closed k,
          Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
      have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
        constantField_specMap_isFiniteEtale k F
      let WF := CategoryTheory.Functor.obj (pullback (j ≫ c)) (originalConstantFieldCover k F)
      let cF := constantBaseChangeCompactificationStructure k F c
      let jF := constantBaseChangeOpen k F c j
      let _ : Algebra F WF.left.functionField := (baseToFunctionField (jF ≫ cF)).toAlgebra
      let pF := WF.left.fromSpecStalk (genericPoint WF.left)
      have hpF : pF ≫ (jF ≫ cF) =
          Spec.map (CommRingCat.ofHom (algebraMap F WF.left.functionField)) :=
        fromSpecStalk_genericPoint_comp_base (jF ≫ cF)
      let A := CurveModel.genericFieldSourceRatFuncAlgebra (jF ≫ cF) pF hpF
      let _ : Algebra (RatFunc F) WF.left.functionField := A.val
      have _ : IsScalarTower F (RatFunc F) WF.left.functionField := A.property.1
      have _ : FunctionField F WF.left.functionField := A.property.2.1
      have _ : HasPrincipalDivisors F WF.left.functionField :=
        CurveModel.genericFieldSource_hasPrincipalDivisors (jF ≫ cF) pF hpF
      constantCoverGeometricRayProjection k κ F c j Ω sigma a =
        constantCoverGeometricRayProjection k κ F c j Ω sigma b) : a = b := by
  have : T2Space Gal(κ/k) := krullTopology_t2
  have : T1Space Gal(κ/k) := T2Space.t1Space
  have : CompactSpace (π).toMonoidHom.ker :=
    ContinuousMonoidHom.compactSpace_ker (G := π₁ᵗ(c, j, x)) (H := Gal(κ/k)) π
  have hπ : Function.Surjective π := by
    intro γ
    obtain ⟨z, hz⟩ := arithmeticFundamentalGroupHom_surjective k κ (j ≫ c) x γ
    exact ⟨tameProjection c j x z,
      (tameArithmeticProjection_apply_projection k κ c j x z).trans hz⟩
  let I := {F : FiniteGaloisIntermediateField k κ // E ≤ F.toIntermediateField}
  let H : I → OpenSubgroup Gal(κ/k) := fun F =>
    AnabelianGeometry.ArithmeticIsomorphisms.nativeConstantCoverFixingGroup k κ
      F.val.toIntermediateField
  have hcofinal : ∀ U : OpenNormalSubgroup Gal(κ/k),
      ∃ i : I, (H i).toSubgroup ≤ (U : Subgroup Gal(κ/k)) := by
    intro U
    obtain ⟨F, hEF, hF⟩ :=
      KummerTheory.exists_finiteGaloisIntermediateField_ge_fixing_le_of_open E U.toOpenSubgroup
    exact ⟨⟨F, hEF⟩, hF⟩
  apply MixedAbelianProSigma.TwoPrimeSet.outerUnivGeometric_eq_of_cofinalPreimageAbelianizations
    sigma π hπ H hcofinal a b
  intro F
  exact preimage_eq_of_geometricRayProjection_eq k κ F.val.toIntermediateField c j sigma a b
    (hab F.val.toIntermediateField F.property)

end FixedGeometricUnits

end FixedOriginalGeometricRay

end EtaleFundamentalGroups.Tame
