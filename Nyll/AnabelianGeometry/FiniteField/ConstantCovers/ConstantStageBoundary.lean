/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFieldRange
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.EtaleFundamentalGroups.Inertia.SourcePlaceRestriction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteConstantRayReindex
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# The actual constant-stage boundary in the original source field

The selected constant cover already has its literal proper compactification
and open immersion. Its actual function-field embedding identifies its
generic source with the original full-constant degree stage. The generic
square therefore identifies its places with the original place restriction.
Its reduced boundary, after forgetting the enlarged constants, is exactly
the modulus used in the original geometric Artin system.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open FunctionField FunctionField.RayClass LocalClassFieldTheory TopologicalSpace

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- A ray quotient comparison that fixes absolute-abelian representatives preserves
the local Artin closures when finite constants are forgotten. -/
theorem rayLocalClosure_forgetConstants_of_mk
    (k E L : Type) [Field k] [Finite k] [Field E] [Finite E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Algebra.IsIntegral k E]
    [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
    [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
    [HasPrincipalDivisors k L] [HasPrincipalDivisors E L]
    (m : FunctionField.RayClass.Modulus E L) (w : Place E L)
    (M : FunctionField.RayClass.Modulus k L)
    (e : (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup M) ≃*
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup m))
    (he : ∀ a : localAbsoluteAbelianProfinite L,
      e (QuotientGroup.mk' (artinRaySubgroup M) a) =
        QuotientGroup.mk' (artinRaySubgroup m) a)
    (g : localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup M) :
    g ∈ (localRayAbsoluteArtin M (w.forgetConstants (K := k))).range.topologicalClosure ↔
      e g ∈ (localRayAbsoluteArtin m w).range.topologicalClosure := by
  let : Algebra w.toValuationSubring (SeparableClosure L) :=
    Algebra.ofSubsemiring w.toValuationSubring
  have : IsScalarTower w.toValuationSubring L (SeparableClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Nontrivial
      (SchemeTheory.normalizationCommAlgCat w.toValuationSubring (SeparableClosure L)) :=
    (inferInstance : Nontrivial (integralClosure w.toValuationSubring (SeparableClosure L)))
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal
    (SchemeTheory.normalizationCommAlgCat w.toValuationSubring (SeparableClosure L)).carrier
  have hQover : Q.LiesOver (IsLocalRing.maximalIdeal w.toValuationSubring) :=
    SchemeTheory.normalizationCommAlgCat_liesOver_maximalIdeal Q
  rw [@localRayAbsoluteArtin_closure_eq_decomposition k L _ _ _ _ _ _ _ _
    M (w.forgetConstants (K := k)) Q hQ.isPrime hQover,
    @localRayAbsoluteArtin_closure_eq_decomposition E L _ _ _ _ _ _ _ _
      m w Q hQ.isPrime hQover]
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨d, ?_⟩
    exact (he (localAbsoluteAbelianizationQuotientMap L d.val)).symm
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    apply e.injective
    exact (he (localAbsoluteAbelianizationQuotientMap L d.val)).trans hd

private theorem connected_of_geometric_integrality {V S : Scheme} {g : V ⟶ S}
    (h : GeometricallyIntegral g) : GeometricallyConnected g := by
  have : GeometricallyIrreducible g :=
    (GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible.le _ _ _ h).2
  exact GeometricallyIrreducible.geometricallyConnected g

attribute [local instance] GeometricallyIrreducible.geometricallyConnected

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]

/-- The nonempty original open inherits geometric integrality. -/
local instance constantStageBoundary_openGeometricallyIntegral :
    GeometricallyIntegral (j ≫ c) := by
  have : Surjective (j ≫ c) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j c

variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]
  (n : ℕ) [NeZero n]

local notation "K" => U.functionField
local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n))
local notation "W" =>
  (CategoryTheory.Functor.obj (pullback (j ≫ c))) (originalConstantFieldCover k E)
local notation "Y" => constantBaseChangeCompactification k E c
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "b" => Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k E))) c
local notation "p" => constantDegreeStageGenericSource k κ Ω (j ≫ c) n
local notation "p₀" => U.fromSpecStalk (genericPoint U)

attribute [local instance] finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- The actual constant-stage compactification retains the original smooth curve dimension. -/
local instance constantStageBoundary_smooth : SmoothOfRelativeDimension 1 cE :=
  inferInstanceAs (SmoothOfRelativeDimension 1
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c))

omit [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsProper c] [SmoothOfRelativeDimension 1 c] in
/-- The actual degree-stage generic source lies over the original open
through the original field inclusion, before extending to the closure. -/
theorem constantStageGenericSource_original :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    p ≫ (W).hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ p₀ := by
  intro baseAlgebra closureAlgebra closureTower
  have : GeometricallyConnected (j ≫ c) :=
    connected_of_geometric_integrality
      (constantStageBoundary_openGeometricallyIntegral (k := k) (c := c) (j := j))
  have : PreGaloisCategory.IsConnected W := constantCover_isConnected k E (j ≫ c)
  have : IsIntegral (W).left := isIntegral_left_of_isConnected_finiteEtale W
  let : Algebra K (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
  let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
  let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
  let e := constantCoverFunctionFieldEquivFullConstantDegreeStage k κ Ω (j ≫ c) n
  have hgeneric : (W).left.fromSpecStalk (genericPoint (W).left) ≫ (W).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (W).left.functionField)) ≫ p₀ :=
    (Spec_functionFieldMap_fromSpecStalk (X := U) («Y» := (W).left) (W).hom
      (finiteEtale_hom_denseRange_of_isConnected W)).symm
  have hcoeff : e.toRingHom.comp (algebraMap K (W).left.functionField) =
      algebraMap K L := by
    apply RingHom.ext
    exact e.commutes
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    (W).left.fromSpecStalk (genericPoint (W).left)) ≫ (W).hom = _
  rw [Category.assoc, hgeneric, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hcoeff]

omit [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
  [IsProper c] [SmoothOfRelativeDimension 1 c] in
/-- The actual stage generic source has the selected finite-constant
coordinate on the literal proper compactification. -/
theorem constantStageGenericSource_base :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    p ≫ (jE ≫ cE) = Spec.map (CommRingCat.ofHom (algebraMap E L)) := by
  intro baseAlgebra closureAlgebra closureTower stageConstantAlgebra
  have : GeometricallyConnected (j ≫ c) :=
    connected_of_geometric_integrality
      (constantStageBoundary_openGeometricallyIntegral (k := k) (c := c) (j := j))
  rw [constantBaseChangeOpen_structure]
  exact constantDegreeStageGenericSource_base k κ Ω (j ≫ c) n

local notation "hp" => constantStageGenericSource_base k κ Ω c j n
local notation "vE" => genericSourcePlaceEquiv cE jE p hp
local notation "mE" => genericSourceBoundaryModulus cE jE p hp

omit [IsLocallyNoetherian X] in
/-- Restricting the actual selected-stage place gives precisely the place
of the original image point in the original open function field. -/
theorem constantStageSourcePlace_restrict :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ (y : closedPoints Y),
    ((vE y).forgetConstants («K» := k)).restrict K =
      openSourcePlaceEquiv c j (finiteSourceClosedPoint b y) := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion y
  let f : Y ⟶ X := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have : IsFinite f :=
    (show IsFiniteEtale ((pullback c).obj (originalConstantFieldCover k E)).hom from
      ((pullback c).obj (originalConstantFieldCover k E)).prop).toIsFinite
  have h :=
    genericSourcePlaceEquiv_restrict_pullback c cE j jE
      p₀ (fromSpecStalk_genericPoint_comp_base (j ≫ c)) p hp f (W).hom
      (coefficientBaseChange_isPullback (originalConstantFieldCover k E).hom c j)
      (constantStageGenericSource_original k κ Ω c j n) y
  exact h

omit [IsLocallyNoetherian X] in
/-- A native place of the selected constant stage lies at the actual
boundary exactly when its original restricted place does. -/
theorem constantStageSourceBoundary_restrict :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ (w : Place E L),
    w ∈ genericSourceBoundaryPlaces cE jE p hp ↔
      (w.forgetConstants («K» := k)).restrict K ∈ openSourceBoundaryPlaces c j := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion w
  let f : Y ⟶ X := ((pullback c).obj (originalConstantFieldCover k E)).hom
  have : IsFinite f :=
    (show IsFiniteEtale ((pullback c).obj (originalConstantFieldCover k E)).hom from
      ((pullback c).obj (originalConstantFieldCover k E)).prop).toIsFinite
  have h :=
    genericSourceBoundaryPlaces_restrict_pullback c cE j jE
      p₀ (fromSpecStalk_genericPoint_comp_base (j ≫ c)) p hp f (W).hom
      (coefficientBaseChange_isPullback (originalConstantFieldCover k E).hom c j)
      (constantStageGenericSource_original k κ Ω c j n) w
  exact h

omit [IsLocallyNoetherian X] in
/-- The literal selected-stage boundary is the actual field-extension
modulus of the original curve, with finite constants forgotten. -/
theorem constantStageBoundaryModulus_eq_baseChange :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    modulusForgetConstants k E L mE = reindexAlongPlaces L
      (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j) := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion
  classical
  apply Finsupp.ext
  intro w
  rw [modulusForgetConstants_apply, reindexAlongPlaces_apply,
    genericSourceBoundaryModulus_apply]
  refine Eq.trans ?_ (openSourceBoundaryModulus_apply c j (w.restrict K)).symm
  have hboundary := constantStageSourceBoundary_restrict k κ Ω c j n
    (w.extendConstants E)
  have hforget : (w.extendConstants E).forgetConstants («K» := k) = w := Place.ext rfl
  rw [hforget] at hboundary
  exact ite_cond_congr (propext hboundary)

omit [IsLocallyNoetherian X] in
/-- The native stage boundary and the geometric Artin system use the
same subgroup of the same original absolute abelian Galois group. -/
theorem constantStageBoundary_artinRaySubgroup :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    artinRaySubgroup mE =
      artinRaySubgroup (reindexAlongPlaces L
        (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j)) := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _
  rw [← artinRaySubgroup_modulusForgetConstants k E L mE
    (genericSourceBoundaryModulus_le_one cE jE p hp),
    constantStageBoundaryModulus_eq_baseChange k κ Ω c j n]

/-- The native geometric-stage ray quotient is compared with the selected
curve's ray quotient through the proved equality before quotienting. -/
def constantStageBoundaryRayEquiv :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    (localAbsoluteAbelianProfinite L ⧸
      artinRaySubgroup (reindexAlongPlaces L
        (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j))) ≃*
        (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup mE) := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _
  exact
    QuotientGroup.quotientMulEquivOfEq
      (constantStageBoundary_artinRaySubgroup k κ Ω c j n).symm

omit [IsLocallyNoetherian X] in
/-- Every original absolute-abelian representative survives the stage
boundary comparison literally. -/
theorem constantStageBoundaryRayEquiv_mk :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    ∀ (a : localAbsoluteAbelianProfinite L),
    constantStageBoundaryRayEquiv k κ Ω c j n
        (QuotientGroup.mk' (artinRaySubgroup
          (reindexAlongPlaces L
            (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j))) a) =
      QuotientGroup.mk' (artinRaySubgroup mE) a := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _ a
  exact
    QuotientGroup.quotientMulEquivOfEq_mk _ _

omit [IsLocallyNoetherian X] in
/-- The same native arithmetic degree is retained by the actual stage
comparison, with full-constant normalization on both sides. -/
theorem constantStageBoundaryRayEquiv_degree :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    ∀ (g : localAbsoluteAbelianProfinite L ⧸
      artinRaySubgroup (reindexAlongPlaces L
        (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j))),
    rayAbelianDegree mE (constantStageBoundaryRayEquiv k κ Ω c j n g) =
      rayAbelianDegree (reindexAlongPlaces L
        (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j)) g := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _ g
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
    (artinRaySubgroup (reindexAlongPlaces L
      (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j))) g
  rw [constantStageBoundaryRayEquiv_mk, rayAbelianDegree_mk, rayAbelianDegree_mk,
    absoluteAbelianDegree_forgetConstants k E L]

omit [IsLocallyNoetherian X] in
/-- Every actual local Artin closure is preserved at the unchanged
valuation ring by the same stage boundary comparison. -/
theorem constantStageBoundaryRayEquiv_localClosure :
    let _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : FiniteDimensional K L :=
      (fullConstantDegreeStage k K Ω n).finiteDimensional
    let _ : Algebra E L :=
      constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
    let _ : IsScalarTower k E L :=
      constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n
    let _ : IsDominant p :=
      constantDegreeStageGenericSource_isDominant k κ Ω (j ≫ c) n
    let _ : IsPreimmersion p :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω (j ≫ c) n
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      [Algebra (RatFunc E) L] [IsScalarTower E (RatFunc E) L] [FunctionField E L]
      [HasPrincipalDivisors k L] [HasPrincipalDivisors E L],
    ∀ (w : Place E L)
    (g : localAbsoluteAbelianProfinite L ⧸
      artinRaySubgroup (reindexAlongPlaces L
        (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j))),
    g ∈ (localRayAbsoluteArtin (reindexAlongPlaces L
      (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j))
        (w.forgetConstants («K» := k))).range.topologicalClosure ↔
      constantStageBoundaryRayEquiv k κ Ω c j n g ∈
        (localRayAbsoluteArtin mE w).range.topologicalClosure := by
  intro baseAlgebra closureAlgebra closureTower stageFiniteDimensional stageConstantAlgebra
    stageConstantTower stageSourceDominant stageSourcePreimmersion _ _ _ _ _ _ _ _ w g
  have h := rayLocalClosure_forgetConstants_of_mk k E L mE w
    (reindexAlongPlaces L
      (show FunctionField.RayClass.Modulus k K from openSourceBoundaryModulus c j))
    (constantStageBoundaryRayEquiv k κ Ω c j n)
    (constantStageBoundaryRayEquiv_mk k κ Ω c j n) g
  dsimp (config := { instances := true }) only [baseAlgebra] at h ⊢
  exact h
end AnabelianGeometry.FiniteField.ArithmeticSection
