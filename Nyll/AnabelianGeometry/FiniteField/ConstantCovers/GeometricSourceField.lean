module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.ConstantPullbackCompositum
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.PointedTameGeometricProjection
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricConstantLift
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeometricRayTransfer
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalMarkedConstantCompositum

/-! # The geometric function field of a marked constant cover -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

private theorem functionFieldMap_of_equal_morphisms
    {Z W : Scheme.{u}} [IsIntegral Z] [IsIntegral W] {f g : Z ⟶ W}
    (hf : DenseRange f) (hg : DenseRange g) (h : f = g) :
    f.denseFieldMap hf = g.denseFieldMap hg := by
  subst g
  rfl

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

omit [IsAlgClosure E κ] [IsSepClosure E κ] in
/-- The fixed original geometric representative reaches the native ray
quotient through the actual geometric-to-stage map, at the original selected
stage point. The exact point equality is supplied by the original alignment. -/
theorem TameGenericMarking.constantCoverGeometricRayProjection_geometric :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Algebra (Y).functionField Ω := M.fieldAlgebra
    let y := (Y).genericExtensionMorphism Ω
    let δ := pointedGeometricTameArithmeticProjection k κ c j y x M.overOriginal
    have hy : y ≫ g = xE :=
      TameGenericMarking.originalGeometricConstantCoverLift_point k κ E (j ≫ c) M
    ∀ γ : π₁ᵉᵗ(y),
    constantCoverRayTameAbelianEquiv k κ E c j Ω
        (constantCoverGeometricRayProjection k κ E c j Ω sigma
          (AbelianProSigmaQuotient.mk Set.univ (π).toMonoidHom.ker (δ γ))) =
      TopologicalAbelianization.mk (π₁ᵗ(cE, jE, xE))
        (tameProjection cE jE xE (pointedFundamentalGroupHom g y xE hy γ)) := by
  intro finiteE coefficient rational tower functionField principal fieldAlgebra y δ hy γ
  apply (TopologicalAbelianization.congr I).injective
  rw [constantCoverGeometricRayProjection_preimage,
    MixedAbelianProSigma.TwoPrimeSet.outerUnivGeometricToPreimageAbelianization_apply_mk,
    TopologicalAbelianization.congr_apply_mk]
  apply congrArg (TopologicalAbelianization.mk (arithmeticPreimage π G))
  apply Subtype.ext
  rw [pointedGeometricTameArithmeticProjection_apply,
    constantCoverTameEquivArithmeticPreimage_coe]
  have hcomp : (pointedFundamentalGroupHom (WE).hom xE x
      (arithmeticConstantFieldLift_comp k E κ (j ≫ c) x)).comp
        (pointedFundamentalGroupHom g y xE hy) =
      pointedFundamentalGroupHom p y x M.overOriginal := by
    simpa only [originalGeometricConstantCoverLift_projection] using
      pointedFundamentalGroupHom_comp g (WE).hom y xE x hy
        (arithmeticConstantFieldLift_comp k E κ (j ≫ c) x)
  exact congrArg (tameProjection c j x) (DFunLike.congr_fun hcomp γ).symm

section FixedGeometricUnits

open AnabelianGeometry.WeightFiltration SchemeTheory FunctionField.RayClass

open EtaleFundamentalGroups.Inertia

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion
  normalizationCommAlgGaloisAction

variable [IsAlgClosed κ] [GeometricallyIntegral c]

local notation "L" => Scheme.functionField (Y)

local notation "cbar" => Limits.pullback.fst (Spec.algebraMap k κ) c

local notation "jbar" => coefficientModelMap (Spec.algebraMap k κ) c j

local notation "q" => (jbar) ≫ (cbar)

local notation "m" => openSourceBoundaryModulus cE jE

/-- The literal finite constant-cover function field inside the fixed
original geometric field. -/
noncomputable def constantCoverGeometricFunctionFieldMap : KE →+* L :=
  (g).denseFieldMap
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange

omit [Finite k] [IsAlgClosure k κ] [FiniteDimensional k E] [IsAlgClosure E κ] [IsSepClosure E κ]
  [IsIntegral C] [IsNormalIntegral C] [CompactSpace X] [QuasiSeparatedSpace X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c] [IsAlgClosed κ] in
/-- The native finite-stage embedding is the restriction of the one fixed
original geometric embedding. Both are compared at the literal selected
geometric point, so there is no additional conjugation choice. -/
theorem TameGenericMarking.constantCoverSourceEmbedding_geometric :
    let _ : Algebra L Ω := M.fieldAlgebra
    ∀ z : KE, constantCoverSourceEmbedding k κ E c j Ω z =
      algebraMap L Ω (constantCoverGeometricFunctionFieldMap k κ E c j z) := by
  intro geometricAlgebra z
  let : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
  have hstage : Scheme.genericExtensionMorphism ZE Ω = xE :=
    constantCoverSourceEmbedding_spec k κ E c j Ω
  have hpoint : (Y).genericExtensionMorphism Ω ≫ g = xE :=
    TameGenericMarking.originalGeometricConstantCoverLift_point k κ E (j ≫ c) M
  have h := matchedGeneric_arithmeticFunctionFieldMap_eq g
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange Ω
    (hpoint.trans hstage.symm)
  exact (DFunLike.congr_fun h z).symm

omit [IsAlgClosure E κ] [IsSepClosure E κ] [IsAlgClosed κ] in
/-- Every original geometric absolute Galois representative has its exact
native ray value at every finite constant stage. The closure coordinates
and scalar restriction are those of the fixed original marking. -/
theorem TameGenericMarking.constantCoverGeometricRayProjection_galois :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    ∀ [Algebra (RatFunc E) KE] [IsScalarTower E (RatFunc E) KE]
      [FunctionField E KE] [HasPrincipalDivisors E KE],
    let _ : Algebra L Ω := M.fieldAlgebra
    have _ : IsSepClosure L Ω := M.geometricClosure
    let _ : Algebra KE L := (constantCoverGeometricFunctionFieldMap k κ E c j).toAlgebra
    let _ : Algebra KE Ω := (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    have _ : IsScalarTower KE L Ω := IsScalarTower.of_algebraMap_eq
      (TameGenericMarking.constantCoverSourceEmbedding_geometric k κ E c j M)
    have _ : IsSepClosure KE Ω := constantCoverSource_isSepClosure k κ E c j Ω
    let e := IsSepClosure.equiv KE (SeparableClosure KE) Ω
    let pY := Scheme.fromSpecStalk (Y) (genericPoint Y)
    let y := ξ L Ω ≫ pY
    let δ := pointedGeometricTameArithmeticProjection k κ c j y x M.overOriginal
    ∀ γ : Gal(Ω/L),
    constantCoverGeometricRayProjection k κ E c j Ω sigma
        (AbelianProSigmaQuotient.mk Set.univ (π).toMonoidHom.ker
          (δ (fieldSourceAbsoluteGaloisHom L Ω pY γ))) =
      QuotientGroup.mk' (artinRaySubgroup m)
        (LocalClassFieldTheory.localAbsoluteAbelianizationQuotientMap KE
          ((AlgEquiv.autCongr e).symm (γ.restrictScalars KE))) := by
  intro finiteE coefficient rational tower functionField principal geometricAlgebra
    geometricClosure stageAlgebra stageClosureAlgebra stageTower stageClosure e pY y δ γ
  let pE := Scheme.fromSpecStalk ZE (genericPoint ZE)
  have hstage : Scheme.genericExtensionMorphism ZE Ω = xE :=
    constantCoverSourceEmbedding_spec k κ E c j Ω
  have hpoint : y ≫ g = xE :=
    TameGenericMarking.originalGeometricConstantCoverLift_point k κ E (j ≫ c) M
  have hpointed (z : Spec (.of Ω) ⟶ ZE)
      (hz : Scheme.genericExtensionMorphism ZE Ω = z) (hzy : y ≫ g = z) :
      pointedFundamentalGroupHom g y z hzy (fieldSourceAbsoluteGaloisHom L Ω pY γ) =
        hz ▸ fieldSourceAbsoluteGaloisHom KE Ω pE (γ.restrictScalars KE) := by
    subst z
    have h := pointedFundamentalGroupHom_fieldSource_eq_absoluteGenericGalois
      (U := ZE) (V := Y) L Ω g pY hzy γ
    rw [absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom] at h
    exact h
  apply (constantCoverRayTameAbelianEquiv k κ E c j Ω).injective
  have hleft := TameGenericMarking.constantCoverGeometricRayProjection_geometric
    k κ E c j M sigma (fieldSourceAbsoluteGaloisHom L Ω pY γ)
  have hright := constantCoverRayTameAbelianEquiv_galois k κ E c j Ω
    (γ.restrictScalars KE)
  exact hleft.trans
    ((congrArg (fun z => TopologicalAbelianization.mk (π₁ᵗ(cE, jE, xE))
      (tameProjection cE jE xE z)) (hpointed xE hstage hpoint)).trans hright.symm)

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Native constant-cover inclusion retains the original arithmetic
function-field map. -/
theorem TameGenericMarking.constantCoverGeometricFunctionFieldMap_original :
    (constantCoverGeometricFunctionFieldMap k κ E c j).comp
        (Scheme.Hom.denseFieldMap rE (finiteEtale_hom_denseRange_of_isConnected WE)) =
      (p).denseFieldMap (TameGenericMarking.projection_denseRange k κ (j ≫ c) M) := by
  have h := functionFieldMap_comp_of_dense rE
    (finiteEtale_hom_denseRange_of_isConnected WE) (g)
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
  exact h.trans (functionFieldMap_of_equal_morphisms _
    (TameGenericMarking.projection_denseRange k κ (j ≫ c) M)
    (originalGeometricConstantCoverLift_projection k κ E (j ≫ c)))

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Native constant-cover inclusion retains the original coefficient map. -/
theorem constantCoverGeometricFunctionFieldMap_coefficient :
    (constantCoverGeometricFunctionFieldMap k κ E c j).comp
        (baseToFunctionField (jE ≫ cE)) =
      (baseToFunctionField (q)).comp (algebraMap E κ) := by
  have hsq : IsPullback (g) (q) (jE ≫ cE) (Spec.algebraMap E κ) := by
    rw [originalGeometricOpen_structure, constantBaseChangeOpen_structure]
    exact originalGeometricConstantCoverLift_isPullback k κ E (j ≫ c)
  apply RingHom.ext
  intro a
  exact functionFieldMap_constantPullback_commutes (jE ≫ cE) (g) (q) hsq
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange a

omit [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- Its range is exactly the compositum of the original arithmetic field
and the literal finite constants inside the fixed geometric field. -/
theorem TameGenericMarking.constantCoverGeometricFunctionFieldMap_range :
    (constantCoverGeometricFunctionFieldMap k κ E c j).fieldRange =
      Subfield.closure
        (Set.range ((p).denseFieldMap
          (TameGenericMarking.projection_denseRange k κ (j ≫ c) M)) ∪
        Set.range ((baseToFunctionField (q)).comp (algebraMap E κ))) := by
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
  let : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
  have hsq : IsPullback rE (jE ≫ cE) (j ≫ c) (Spec.algebraMap k E) := by
    have hs := constantBaseChangeOpen_structure k E c j
    exact Eq.mpr (congrArg (fun t : ZE ⟶ Spec (.of E) =>
      IsPullback rE t (j ≫ c) (Spec.algebraMap k E)) hs)
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j ≫ c)).flip
  let φ := Scheme.Hom.denseFieldMap rE (finiteEtale_hom_denseRange_of_isConnected WE)
  let β := constantCoverGeometricFunctionFieldMap k κ E c j
  have hgen : IntermediateField.adjoin E (Set.range φ) = ⊤ :=
    constantPullback_adjoin_functionFieldMap E (j ≫ c) rE (jE ≫ cE) hsq
      (finiteEtale_hom_denseRange_of_isConnected WE)
  have h := fieldRange_eq_adjoin_constants φ hgen β
  have hsub := congrArg (@IntermediateField.toSubfield X.functionField L _ _
    (β.comp φ).toAlgebra) h
  rw [IntermediateField.adjoin_toSubfield] at hsub
  change β.fieldRange = Subfield.closure
    (Set.range (β.comp φ) ∪ Set.range (β.comp (baseToFunctionField (jE ≫ cE)))) at hsub
  rw [TameGenericMarking.constantCoverGeometricFunctionFieldMap_original k κ E c j M,
    constantCoverGeometricFunctionFieldMap_coefficient] at hsub
  exact hsub

omit [IsAlgClosure E κ] [IsSepClosure E κ] [Finite k]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] in
include M in
/-- Every element of the actual geometric function field descends to an
actual finite constant cover beyond any initial finite constants. The map is
the original geometric projection, not an unspecified field isomorphism. -/
theorem TameGenericMarking.exists_constantCoverGeometricFunctionFieldMap_preimage
    (z : L) :
    ∃ (F : IntermediateField k κ) (hF : FiniteDimensional k F),
      have _ : FiniteDimensional k F := hF
      E ≤ F ∧
      have _ : IsAlgClosure F κ :=
        ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) F⟩
      have _ : IsSepClosure F κ :=
        ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k F κ⟩
      have _ : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F))) :=
        constantField_specMap_isFiniteEtale k F
      z ∈ (constantCoverGeometricFunctionFieldMap k κ F c j).fieldRange := by
  have : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y inferInstance
  let hp := TameGenericMarking.projection_denseRange k κ (j ≫ c) M
  let φ := (p).denseFieldMap hp
  let : Algebra X.functionField L := φ.toAlgebra
  have hsq : IsPullback (p) (q) (j ≫ c) (Spec.algebraMap k κ) := by
    rw [originalGeometricOpen_structure]
    exact (IsPullback.of_hasPullback (Spec.algebraMap k κ) (j ≫ c)).flip
  have hgenκ : IntermediateField.adjoin κ (Set.range φ) = ⊤ :=
    constantPullback_adjoin_functionFieldMap κ (j ≫ c) (p) (q) hsq hp
  have h := fieldRange_eq_adjoin_constants φ hgenκ (RingHom.id L)
  have hsub := congrArg (@IntermediateField.toSubfield X.functionField L _ _
    ((RingHom.id L).comp φ).toAlgebra) h
  change (RingHom.id L).fieldRange =
    (IntermediateField.adjoin X.functionField (Set.range (algebraMap κ L))).toSubfield at hsub
  have hgen : IntermediateField.adjoin X.functionField
      (Set.range (algebraMap κ L)) = ⊤ :=
    IntermediateField.toSubfield_injective (hsub.symm.trans
      (RingHom.fieldRange_eq_top_iff.mpr Function.surjective_id))
  obtain ⟨F, hfinite, hEF, hx⟩ :=
    Algebra.exists_finite_constants_of_adjoin_eq_top hgen E z
  refine ⟨F, hfinite, ?_⟩
  intro finiteF
  refine ⟨hEF, ?_⟩
  intro etaleF
  rw [TameGenericMarking.constantCoverGeometricFunctionFieldMap_range k κ F c j M]
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hx
  exact hx

omit [Finite k] [IsSepClosure k κ] [IsSepClosed κ] [FiniteDimensional k E]
  [IsAlgClosure E κ] [IsSepClosure E κ] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian X]
  [CompactSpace X] [QuasiSeparatedSpace X] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsAlgClosed κ] in
/-- The native function-field embeddings commute with every original
inclusion of finite constants. -/
theorem constantCoverGeometricFunctionFieldMap_inclusion
    (F : IntermediateField k κ) [FiniteDimensional k F]
    [IsAlgClosure F κ] [IsSepClosure F κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))] (hEF : E ≤ F) :
    let r := constantIntermediatePullbackMap k κ E F hEF (j ≫ c)
    have _ : CategoryTheory.PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
      let W := FiniteEtale.mk r
      let : ConnectedSpace W.left := nestedConstantCover_connected k κ (j ≫ c) F
      exact isConnected_of_connectedSpace_left W
    (constantCoverGeometricFunctionFieldMap k κ F c j).comp
        (r.denseFieldMap (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r))) =
      constantCoverGeometricFunctionFieldMap k κ E c j := by
  intro r connected
  have h := functionFieldMap_comp_of_dense r
    (finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r))
    (originalGeometricConstantCoverLift k κ F (j ≫ c))
    (originalGeometricConstantCoverLift_surjective k κ F (j ≫ c)).surj.denseRange
  exact h.trans (functionFieldMap_of_equal_morphisms _
    (originalGeometricConstantCoverLift_surjective k κ E (j ≫ c)).surj.denseRange
    (originalGeometricConstantCoverLift_inclusion k κ E (j ≫ c) F hEF))

end FixedGeometricUnits

end FixedOriginalGeometricRay

end EtaleFundamentalGroups.Tame
