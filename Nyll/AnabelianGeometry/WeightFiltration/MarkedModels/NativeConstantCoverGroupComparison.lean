/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.CorrectedConstantCoverMixed
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionField
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FunctionField
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGeometricCharacters
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.ArithmeticRestrictionQuotients
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Corrected arithmetic labels of the actual finite constant cover

The actual pointed cover group compares with the original arithmetic
preimage. A correction inside the preimage gives the literal inclusion of
relative Galois labels. This comparison precedes either quotient operation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The full-group correction and its strict arithmetic labels. -/
structure CorrectedConstantCoverGroupData
    {P V Γ Δ : Type*} [Group P] [TopologicalSpace P] [Group V] [TopologicalSpace V]
    [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ]
    (q : P →ₜ* Γ) (qV : V →ₜ* Δ) (G : OpenSubgroup Γ)
    (I : V ≃ₜ* arithmeticPreimage q G) (a : G ≃ₜ* Δ) (d : Δ) (r : Δ →ₜ* Γ) where
  /-- The correction in the original preimage. -/
  correction : arithmeticPreimage q G
  /-- Its actual label for the relative field. -/
  correctionLabel : reparametrizedArithmetic q G a correction = d
  /-- The corrected inclusion respects the literal embedded labels. -/
  strictLabel : ∀ x, q (correction * I x * correction⁻¹).val = r (qV x)

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  (E : IntermediateField k κ)

/-- The original fixing subgroup of the finite constants, with its openness proof. -/
def nativeConstantCoverFixingGroup [FiniteDimensional k E] : OpenSubgroup Gal(κ/k) :=
  ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩

/-- Embed the relative Galois group in the original group by scalar restriction. -/
def nativeConstantCoverRestriction : Gal(κ/E) →ₜ* Gal(κ/k) :=
  ⟨AlgEquiv.restrictScalarsHom k, InfiniteGalois.restrictScalarsHom_continuous k E κ⟩

/-- The literal inclusion of relative Galois labels is injective. -/
theorem nativeConstantCoverRestriction_injective :
    Function.Injective (nativeConstantCoverRestriction k κ E) :=
  AlgEquiv.restrictScalars_injective k

variable [IsSepClosure k κ] [IsSepClosed κ]
  [FiniteDimensional k E] [hSepE : IsSepClosure E κ]
  [hFE : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [hX : ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [hGeom : GeometricallyConnected f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)

local notation "q" => arithmeticFundamentalGroupHom k κ f xi
local notation "qE" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f)
  (arithmeticConstantFieldLift k E κ f xi)
local notation "G" => nativeConstantCoverFixingGroup k κ E
local notation "aE" => KummerTheory.fixingSubgroupContinuousEquiv E

/-- The actual constant-cover group comparison with the corrected label. -/
theorem nonempty_nativeConstantCoverCorrectedGroupData :
    Nonempty (CorrectedConstantCoverGroupData q qE G
      (constantCoverGroupEquivArithmeticPreimage k κ E f xi G rfl) aE
      (arithmeticConstantFieldComparisonOverE k E κ f xi)
      (nativeConstantCoverRestriction k κ E)) := by
  let I := constantCoverGroupEquivArithmeticPreimage k κ E f xi G rfl
  have ha (σ : G) (z : κ) : aE σ z = (σ : Gal(κ/k)) z := rfl
  obtain ⟨c, hc, hstrict⟩ :=
    exists_constantCover_group_innerCorrection k κ E f xi G rfl aE ha
  refine ⟨⟨c, hc, ?_⟩⟩
  intro x
  let y := innerCorrectedGroupEquiv I c x
  have hy : reparametrizedArithmetic q G aE y = qE x := hstrict x
  have hrestr : nativeConstantCoverRestriction k κ E
      (reparametrizedArithmetic q G aE y) = q y.val :=
    AlgEquiv.ext (ha (restrictedArithmetic q G y))
  exact hrestr.symm.trans (congrArg (nativeConstantCoverRestriction k κ E) hy)

end AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

universe u

open CategoryTheory.PreGaloisCategory AlgebraicCurve SchemeTheory
open AnabelianGeometry.ArithmeticIsomorphisms

section NativeTameConstantCover

attribute [local instance] Inertia.placeBaseAmbientAlgebra Inertia.placeBaseAmbientTower
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [GeometricallyConnected (j ≫ c)]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω] [IsSepClosed Ω]

local notation "fC" => j ≫ c
local notation "WC" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale U) (pullback fC)
  (originalConstantFieldCover k E)
local notation "cE" => constantBaseChangeCompactificationStructure k E c
local notation "jE" => constantBaseChangeOpen k E c j
local notation "xC" => U.genericExtensionMorphism Ω
local notation "xE" => arithmeticConstantFieldLift k E κ fC xC
local notation "iE" => pointedFundamentalGroupHom
  (CategoryTheory.Comma.hom (MorphismProperty.Comma.toComma WC)) xE xC
  (arithmeticConstantFieldLift_comp k E κ fC xC)
local notation "πC" => arithmeticFundamentalGroupHom k κ fC xC
local notation "πtC" => tameArithmeticProjection k κ c j xC
local notation "GC" => nativeConstantCoverFixingGroup k κ E
local notation "IC" => constantCoverGroupEquivArithmeticPreimage k κ E fC xC GC rfl
local notation "TC" => π₁ᵗ(cE, jE, xE)
local notation "HC" => arithmeticPreimage πtC GC


/-- The function-field embedding of the original arithmetic fiber point
of the actual finite constant cover. -/
noncomputable def constantCoverSourceEmbedding : (WC).left.functionField →+* Ω :=
  let : Algebra U.functionField (WC).left.functionField := finiteEtaleFunctionFieldAlgebra WC
  (finiteEtaleGenericHomFunctionFieldAlgHom WC
    (fiberObjEquivHom xC WC (arithmeticConstantFieldFiberPoint k E κ fC xC))).toRingHom

/-- The original covering-field embedding retains the original field
coefficients. -/
theorem constantCoverSourceEmbedding_original :
    let : Algebra U.functionField (WC).left.functionField := finiteEtaleFunctionFieldAlgebra WC
    (constantCoverSourceEmbedding k κ E c j Ω).comp
        (algebraMap U.functionField (WC).left.functionField) = algebraMap U.functionField Ω := by
  intro a
  apply RingHom.ext
  intro z
  exact (finiteEtaleGenericHomFunctionFieldAlgHom WC
    (fiberObjEquivHom xC WC (arithmeticConstantFieldFiberPoint k E κ fC xC))).commutes z

/-- The supplied source embedding recovers the same original arithmetic
point, not merely an isomorphic generic point. -/
theorem constantCoverSourceEmbedding_spec :
    Spec.map (CommRingCat.ofHom (constantCoverSourceEmbedding k κ E c j Ω)) ≫
      (WC).left.fromSpecStalk (genericPoint (WC).left) = xE :=
  finiteEtaleGenericHomFunctionFieldAlgHom_spec WC
    (fiberObjEquivHom xC WC (arithmeticConstantFieldFiberPoint k E κ fC xC))

variable [IsSepClosure U.functionField Ω]

/-- The original supplied separable closure remains a separable closure
of the actual embedded finite constant-cover field. -/
theorem constantCoverSource_isSepClosure :
    let : Algebra (WC).left.functionField Ω :=
      (constantCoverSourceEmbedding k κ E c j Ω).toAlgebra
    IsSepClosure (WC).left.functionField Ω := by
  intro a
  let : Algebra U.functionField (WC).left.functionField := finiteEtaleFunctionFieldAlgebra WC
  have : IsScalarTower U.functionField (WC).left.functionField Ω :=
    IsScalarTower.of_algebraMap_eq'
      (constantCoverSourceEmbedding_original k κ E c j Ω).symm
  exact ⟨IsSepClosure.sep_closed U.functionField,
    Algebra.isSeparable_tower_top_of_isSeparable U.functionField (WC).left.functionField Ω⟩

variable [Finite k] [IsAlgClosure k κ] [IsSepClosure k κ]
  [FiniteDimensional k E] [IsIntegral X] [IsNormalIntegral X]
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyConnected c]
  [IsOpenImmersion j]

/-- The actual finite constant-field pullback is smooth of relative dimension one. -/
local instance nativeConstantCoverCompactification_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (constantBaseChangeCompactificationStructure k E c) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom c).flip
    (inferInstance : SmoothOfRelativeDimension 1 c)

/-- The actual finite constant-cover tame group is the actual arithmetic
preimage in the original tame group. Its values on original etale
representatives characterize it uniquely, so no stage map is an input. -/
theorem existsUnique_constantCoverTameEquivArithmeticPreimage :
    ∃! I : TC ≃ₜ* HC,
      ∀ γ : π₁ᵉᵗ(xE), (I (tameProjection cE jE xE γ)).val =
        tameProjection c j xC (iE γ) := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have hqmem (y : arithmeticPreimage πC GC) :
      tameProjection c j xC y.val ∈ HC := by
    change πtC (tameProjection c j xC y.val) ∈ GC
    rw [tameArithmeticProjection_apply_projection]
    exact y.property
  let qH : arithmeticPreimage πC GC →ₜ* HC :=
    { toFun := fun y => ⟨tameProjection c j xC y.val, hqmem y⟩
      map_one' := Subtype.ext (tameProjection c j xC).map_one
      map_mul' := fun y z => Subtype.ext ((tameProjection c j xC).map_mul y.val z.val)
      continuous_toFun := ((tameProjection c j xC).continuous.comp
        continuous_subtypeVal).subtype_mk hqmem }
  have hqH : Function.Surjective qH := by
    intro y
    obtain ⟨γ, hγ⟩ := tameProjection_surjective c j xC y.val
    have hγG : γ ∈ arithmeticPreimage πC GC := by
      change πC γ ∈ GC
      rw [← tameArithmeticProjection_apply_projection k κ c j xC γ, hγ]
      exact y.property
    exact ⟨⟨γ, hγG⟩, Subtype.ext hγ⟩
  let q := qH.comp (ContinuousMonoidHom.ofClass IC)
  have hq : Function.Surjective q := hqH.comp (IC).surjective
  have hqval (γ : π₁ᵉᵗ(xE)) : (q γ).val = tameProjection c j xC (iE γ) :=
    congrArg (tameProjection c j xC)
      (constantCoverGroupEquivArithmeticPreimage_coe k κ E fC xC GC rfl γ)
  have hker : (tameProjection cE jE xE).toMonoidHom.ker = q.toMonoidHom.ker := by
    rw [← constantCover_tameProjection_ker k κ (ringChar k) c j E Ω]
    apply Subgroup.ext
    intro γ
    constructor
    · intro h
      apply Subtype.ext
      exact (hqval γ).trans h
    · intro h
      exact (hqval γ).symm.trans (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := exists_continuous_factor_of_surjective
    (tameProjection cE jE xE) (tameProjection_surjective cE jE xE) q hker.le
  have ht' (γ : π₁ᵉᵗ(xE)) : t (tameProjection cE jE xE γ) = q γ :=
    congrArg (fun a : π₁ᵉᵗ(xE) →ₜ* HC => a γ) ht
  have htbij : Function.Bijective t := by
    constructor
    · apply (MonoidHom.ker_eq_bot_iff (f := t.toMonoidHom)).mp
      apply le_antisymm _ bot_le
      intro z hz
      obtain ⟨γ, rfl⟩ := tameProjection_surjective cE jE xE z
      have hγ : γ ∈ q.toMonoidHom.ker := (ht' γ).symm.trans hz
      exact (show γ ∈ (tameProjection cE jE xE).toMonoidHom.ker from hker.symm ▸ hγ)
    · intro y
      obtain ⟨γ, hγ⟩ := hq y
      exact ⟨tameProjection cE jE xE γ, (ht' γ).trans hγ⟩
  let I : TC ≃ₜ* HC :=
    ContinuousMulEquiv.ofBijectiveCompactToT2 t.toMonoidHom t.continuous htbij
  have hI (γ : π₁ᵉᵗ(xE)) : (I (tameProjection cE jE xE γ)).val =
      tameProjection c j xC (iE γ) := (congrArg Subtype.val (ht' γ)).trans (hqval γ)
  refine ⟨I, hI, ?_⟩
  intro J hJ
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨γ, rfl⟩ := tameProjection_surjective cE jE xE z
  exact Subtype.ext ((hJ γ).trans (hI γ).symm)

/-- The unique original constant-cover comparison on native tame groups. -/
noncomputable def constantCoverTameEquivArithmeticPreimage : TC ≃ₜ* HC :=
  (existsUnique_constantCoverTameEquivArithmeticPreimage k κ E c j Ω).choose

/-- Every original representative is sent by the original pointed inclusion. -/
theorem constantCoverTameEquivArithmeticPreimage_coe (γ : π₁ᵉᵗ(xE)) :
    (constantCoverTameEquivArithmeticPreimage k κ E c j Ω
      (tameProjection cE jE xE γ)).val = tameProjection c j xC (iE γ) :=
  (existsUnique_constantCoverTameEquivArithmeticPreimage k κ E c j Ω).choose_spec.1 γ

variable [IsAlgClosure E κ] [IsSepClosure E κ]

/-- Over the original finite field, the constructed tame comparison preserves
the cover's literal arithmetic marking over E. No inner correction is chosen. -/
theorem constantCoverTameEquivArithmeticPreimage_arithmetic (z : TC) :
    reparametrizedArithmetic πtC GC (KummerTheory.fixingSubgroupContinuousEquiv E)
        (constantCoverTameEquivArithmeticPreimage k κ E c j Ω z) =
      tameArithmeticProjection E κ cE jE xE z := by
  obtain ⟨γ, rfl⟩ := tameProjection_surjective cE jE xE z
  have hlabels : restrictedArithmetic πtC GC
      (constantCoverTameEquivArithmeticPreimage k κ E c j Ω
        (tameProjection cE jE xE γ)) = restrictedArithmetic πC GC (IC γ) := by
    apply Subtype.ext
    exact (congrArg πtC
      (constantCoverTameEquivArithmeticPreimage_coe k κ E c j Ω γ)).trans
      ((tameArithmeticProjection_apply_projection k κ c j xC (iE γ)).trans
        (congrArg πC
          (constantCoverGroupEquivArithmeticPreimage_coe k κ E fC xC GC rfl γ)).symm)
  change KummerTheory.fixingSubgroupContinuousEquiv E
    (restrictedArithmetic πtC GC _) = _
  rw [hlabels]
  have h := constantCoverGroupEquivArithmeticPreimage_arithmetic k κ E fC xC GC rfl
    (KummerTheory.fixingSubgroupContinuousEquiv E) (fun _ _ => rfl) γ
  have hnative := tameArithmeticProjection_apply_projection E κ cE jE xE γ
  rw [constantBaseChangeOpen_structure] at hnative
  exact h.trans hnative.symm

section NativeMarkedQuotients

open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

attribute [local instance] arithmeticPreimage_compactSpace restrictedGeometric_compactSpace

local notation "πE" => tameArithmeticProjection E κ cE jE xE
local notation "I" => constantCoverTameEquivArithmeticPreimage k κ E c j Ω
local notation "D" => Subgroup.subgroupOf
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πtC)) (OpenSubgroup.toSubgroup HC)

/-- The original native constant-cover comparison identifies the literal
geometric kernels, by its proved arithmetic labeling. -/
theorem constantCoverTameEquivArithmeticPreimage_geometricKernel :
    (πE).toMonoidHom.ker.map (I).toMonoidHom = D := by
  let a := KummerTheory.fixingSubgroupContinuousEquiv E
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have ha : a (restrictedArithmetic πtC GC (I z)) = 1 :=
      (constantCoverTameEquivArithmeticPreimage_arithmetic k κ E c j Ω z).trans hz
    exact congrArg Subtype.val (a.injective (ha.trans a.map_one.symm))
  · intro hy
    refine ⟨(I).symm y, ?_, (I).apply_symm_apply y⟩
    have hy' : restrictedArithmetic πtC GC y = 1 := Subtype.ext hy
    exact (constantCoverTameEquivArithmeticPreimage_arithmetic
      k κ E c j Ω ((I).symm y)).symm.trans
      ((congrArg (reparametrizedArithmetic πtC GC a) ((I).apply_symm_apply y)).trans
        ((congrArg a hy').trans a.map_one))

local instance constantCoverTameGeometricKernel_compactSpace :
    CompactSpace (tameArithmeticProjection E κ
      (constantBaseChangeCompactificationStructure k E c) (constantBaseChangeOpen k E c j)
      (arithmeticConstantFieldLift k E κ (j ≫ c)
        (U.genericExtensionMorphism Ω))).toMonoidHom.ker := by
  have : T2Space Gal(κ/E) := krullTopology_t2
  have : T1Space Gal(κ/E) := T2Space.t1Space
  exact ContinuousMonoidHom.compactSpace_ker (G := TC) (H := Gal(κ/E)) πE

/-- The original mixed quotient of the native constant cover is the actual
preimage in the original mixed quotient. -/
noncomputable def constantCoverTameMixedQuotientEquiv (sigma : Set ℕ) :
    ArithmeticQuotient sigma (πE).toMonoidHom.ker ≃ₜ*
      arithmeticPreimage (arithmeticProjection sigma πtC) GC :=
  (arithmeticCongr sigma (πE).toMonoidHom.ker D I
    (constantCoverTameEquivArithmeticPreimage_geometricKernel k κ E c j Ω)).trans
      (arithmeticRestrictionEquiv πtC GC sigma)

/-- The mixed comparison retains the original native tame representative. -/
theorem constantCoverTameMixedQuotientEquiv_apply_mk (sigma : Set ℕ) (z : TC) :
    (constantCoverTameMixedQuotientEquiv k κ E c j Ω sigma
      (arithmeticMk sigma (πE).toMonoidHom.ker z)).val =
        arithmeticMk sigma (πtC).toMonoidHom.ker (I z).val := rfl

/-- The actual finite-extension marking is preserved by the mixed comparison. -/
theorem constantCoverTameMixedQuotientEquiv_arithmetic (sigma : Set ℕ)
    (z : ArithmeticQuotient sigma (πE).toMonoidHom.ker) :
    reparametrizedArithmetic (arithmeticProjection sigma πtC) GC
        (KummerTheory.fixingSubgroupContinuousEquiv E)
        (constantCoverTameMixedQuotientEquiv k κ E c j Ω sigma z) =
      arithmeticProjection sigma πE z := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticKernel sigma (πE).toMonoidHom.ker) z
  exact constantCoverTameEquivArithmeticPreimage_arithmetic k κ E c j Ω a

end NativeMarkedQuotients

end NativeTameConstantCover

end EtaleFundamentalGroups.Tame
