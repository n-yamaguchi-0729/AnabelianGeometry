/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFieldRange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionRestrictionTransport
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNativeArtinTransfer
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverAbelianTransfer
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.SuppliedClosureMarkedTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceClosureComparison
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.FirstQuotientAbelianization
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Logic.Function.Basic
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure

/-!
# The original marked map on each actual constant function-field stage

The selected point of the original constant cover determines the embedding
of its function field in the supplied closure. Its literal image is the
full-constant degree stage. Extending the resulting generic source to the
same closure recovers that selected point, and the specified separable-closure
equivalence supplies its native point.

These actual point comparisons transport the already constructed marked
constant-cover map. Both its full first quotient and its arithmetic
abelianization retain the restriction of the same original marked map.
The ambient and native group coordinates in the original arithmetic
inverse-image subgroup are kept explicitly for relative transfer.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open FunctionField

namespace AnabelianGeometry.FiniteField.ArithmeticSection

section RepresentativeNaturality

universe uP uG uN

private theorem abelianPreimageSquare_of_firstRepresentatives
    {P Q : Type uP}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q]
    {Γ : Type uG} [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) (π' : Q →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticFirstQuotient π.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient π'.toMonoidHom.ker)
    (he : ∀ x, arithmeticFirstProjection π' (e x) = arithmeticFirstProjection π x)
    (U : OpenNormalSubgroup Γ)
    {A B : Type uN}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (D : Subgroup A) (E : Subgroup B) [D.Normal] [E.Normal]
    (f : ArithmeticFirstQuotient D ≃ₜ* ArithmeticFirstQuotient E)
    (T : A ≃ₜ* (arithmeticPreimageCover π U).toSubgroup)
    (S : B ≃ₜ* (arithmeticPreimageCover π' U).toSubgroup)
    (hfirst : ∀ (g : A) (h : B),
      f (arithmeticFirstMk D g) = arithmeticFirstMk E h →
      e (arithmeticFirstMk π.toMonoidHom.ker (T g).val) =
        arithmeticFirstMk π'.toMonoidHom.ker (S h).val) :
    ∀ z : TopologicalAbelianization A,
    TopologicalAbelianization.congr S (arithmeticAbelianEquivOfFirst D E f z) =
      arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U
        (TopologicalAbelianization.congr T z) := by
  have abelianProjectionSurjective := TopologicalAbelianization.surjective_mk A
  refine abelianProjectionSurjective.forall.mpr ?_
  intro g
  obtain ⟨h, hh⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel E)
    (f (arithmeticFirstMk D g))
  have nativeComparison := arithmeticAbelianEquivOfFirst_mk_of_first_eq
    D E f g h hh.symm
  have coverComparison := arithmeticPreimageCoverAbelianEquivOfFirst_mk_of_first_eq
    π π' e he U (T g) (S h) (hfirst g h hh.symm)
  have leftComparison :=
    (congrArg (TopologicalAbelianization.congr S) nativeComparison).trans
      (TopologicalAbelianization.congr_apply_mk S h)
  have rightComparison :=
    (congrArg (arithmeticPreimageCoverAbelianEquivOfFirst π π' e he U)
      (TopologicalAbelianization.congr_apply_mk T g)).trans coverComparison
  exact leftComparison.trans rightComparison.symm

end RepresentativeNaturality

attribute [local instance] constantCoverTopologicalGroup

/-- The Krull separation proof with the supplied closure's actual separability certificate. -/
theorem constantStageGalois_t1Space (F K : Type) [Field F] [Field K] [Algebra F K]
    (h : IsSepClosure F K) : T1Space Gal(K/F) := by
  have : Algebra.IsSeparable F K := h.separable
  have : Algebra.IsIntegral F K := ⟨Algebra.IsSeparable.isIntegral F⟩
  have : T2Space Gal(K/F) := krullTopology_t2 (K := F) (L := K)
  exact T2Space.t1Space

section Constants

variable (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] (n : ℕ) [NeZero n]

local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))

/-- The actual open normal constant subgroup fixing the degree stage. -/
def constantDegreeOpenNormal : OpenNormalSubgroup Gal(κ/k) := by
  have : IsSepClosed κ := IsSepClosure.sep_closed k
  refine { toSubgroup := (E).fixingSubgroup, isOpen' := ?_, isNormal' := ?_ }
  · have : FiniteDimensional k E := (finiteConstantsInClosure k κ n).finiteDimensional
    exact (E).fixingSubgroup_isOpen
  · rw [← IntermediateField.restrictNormalHom_ker E]
    infer_instance

/-- The constant subgroup has the same literal automorphisms, now
viewed over the actual finite constant field. -/
def constantDegreeGaloisEquiv :
    let _ : IsSepClosed κ := IsSepClosure.sep_closed k
    (constantDegreeOpenNormal k κ n).toOpenSubgroup ≃ₜ* Gal(κ/E) := by
  intro hclosed
  have : FiniteDimensional k E := (finiteConstantsInClosure k κ n).finiteDimensional
  exact KummerTheory.fixingSubgroupContinuousEquiv E

/-- The constant-field relabeling fixes the actual value of every
automorphism on the common constant closure. -/
theorem constantDegreeGaloisEquiv_apply
    (σ : (constantDegreeOpenNormal k κ n).toOpenSubgroup) (x : κ) :
    constantDegreeGaloisEquiv k κ n σ x = (σ : Gal(κ/k)) x := rfl

/-- The supplied constant closure is also a separable closure of its actual finite degree stage. -/
theorem constantStageConstants_isSepClosure [IsSepClosed κ] : IsSepClosure E κ :=
  ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩

end Constants

attribute [local instance] finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageConstants_isSepClosure

section SingleStage

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f] [GeometricallyIntegral f]

variable [Algebra (RatFunc k) U.functionField]
  [let : Algebra k U.functionField := f.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]
  (n : ℕ) [NeZero n]

local notation "K" => U.functionField
local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n))
local notation "W" => (CategoryTheory.Functor.obj (pullback f)) (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f
local notation "p" => constantDegreeStageGenericSource k κ Ω f n
local notation "x" => U.genericExtensionMorphism Ω
local notation "y" => arithmeticConstantFieldLift k E κ f x
local notation "s" => ξ L (SeparableClosure L) ≫ p
local notation "t" => ξ L Ω ≫ p
local notation "eΩ" => IsSepClosure.equiv L (SeparableClosure L) Ω
local notation "G" => constantDegreeOpenNormal k κ n

/-- The actual stage source extends to the original selected cover point. -/
theorem constantStageSuppliedPoint_eq_selected :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    t = y := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
  let := constantCoverGenericFieldAlgebra k κ Ω f E
  exact (constantDegreeStageGenericSource_extension k κ Ω f n).trans
    (constantCover_genericPoint k κ Ω f E)

local notation "hpoint" => constantStageSuppliedPoint_eq_selected k κ Ω f n
local notation "C" => continuousConjAut (eqToIso (congrArg fiber hpoint))

/-- The original stage group in the supplied ambient closure is the
literal original arithmetic inverse-image subgroup. -/
def constantStageSuppliedSourcePreimageEquiv :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    π₁ᵉᵗ(t) ≃ₜ* (arithmeticPreimageCover
      (arithmeticFundamentalGroupHom k κ f x) G).toSubgroup := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
  exact
    (C).trans (constantCoverGroupEquivArithmeticPreimage k κ E f x
      (OpenNormalSubgroup.toOpenSubgroup G) rfl)

/-- The ambient subgroup coordinate is the actual original pointed
covering inclusion, with the original stage source square. -/
theorem constantStageSuppliedSourcePreimageEquiv_coe :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    ∀ (g : π₁ᵉᵗ(t)),
    (constantStageSuppliedSourcePreimageEquiv k κ Ω f n g).val =
      pointedFundamentalGroupHom (W).hom t x
        (constantDegreeStageGenericSource_extension_comp k κ Ω f n) g := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure g
  exact
    (constantCoverGroupEquivArithmeticPreimage_coe k κ E f x (OpenNormalSubgroup.toOpenSubgroup G)
      rfl (C g)).trans
        (pointedFundamentalGroupHom_transport_source (W).hom x hpoint
          (constantDegreeStageGenericSource_extension_comp k κ Ω f n)
          (arithmeticConstantFieldLift_comp k E κ f x) g)

/-- The native stage source is compared with the original selected lift
through its specified actual separable-closure equivalence. -/
def constantStageSourceGroupEquiv :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    π₁ᵉᵗ(s) ≃ₜ* π₁ᵉᵗ(y) := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
  exact
    (fieldSourceClosureGroupEquiv p eΩ).trans C

/-- Native source groups retain the actual original arithmetic subgroup. -/
def constantStageSourcePreimageEquiv :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    π₁ᵉᵗ(s) ≃ₜ* (arithmeticPreimageCover
      (arithmeticFundamentalGroupHom k κ f x) G).toSubgroup := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
  exact
    (fieldSourceClosureGroupEquiv p eΩ).trans
        (constantStageSuppliedSourcePreimageEquiv k κ Ω f n)

/-- The native subgroup coordinate is the original selected covering
inclusion after the specified native source comparison. -/
theorem constantStageSourcePreimageEquiv_coe :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    ∀ (g : π₁ᵉᵗ(s)),
    (constantStageSourcePreimageEquiv k κ Ω f n g).val =
      pointedFundamentalGroupHom (W).hom y x
        (arithmeticConstantFieldLift_comp k E κ f x)
        (constantStageSourceGroupEquiv k κ Ω f n g) := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure g
  have suppliedCoordinate :=
    constantStageSuppliedSourcePreimageEquiv_coe k κ Ω f n
      (fieldSourceClosureGroupEquiv p eΩ g)
  have selectedTransport :=
    pointedFundamentalGroupHom_transport_source (W).hom x hpoint
      (constantDegreeStageGenericSource_extension_comp k κ Ω f n)
      (arithmeticConstantFieldLift_comp k E κ f x)
      (fieldSourceClosureGroupEquiv p eΩ g)
  exact suppliedCoordinate.trans selectedTransport.symm

local notation "T" => constantStageSourceGroupEquiv k κ Ω f n
local notation "πs" => arithmeticFundamentalGroupHom E κ fE s
local notation "πy" => arithmeticFundamentalGroupHom E κ fE y

/-- The actual native-to-selected comparison preserves the same
finite-constant arithmetic labels. -/
theorem constantStageSourceGroupEquiv_arithmetic :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    ∀ (g : π₁ᵉᵗ(s)),
    πy (T g) = πs g := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure g
  obtain ⟨a, ha⟩ := ArithmeticIsomorphisms.arithmeticFundamentalGroupHom_fiberIso_conjugate
    E κ fE t y (eqToIso (congrArg fiber hpoint))
  exact (ha (fieldSourceClosureGroupEquiv p eΩ g)).trans
    ((GaloisCohomology.galois_conjugation_eq_of_finite_base E κ a
      (arithmeticFundamentalGroupHom E κ fE t
        (fieldSourceClosureGroupEquiv p eΩ g))).trans
      (fieldSourceClosureGroupEquiv_arithmetic E κ fE p eΩ g))

/-- The same native source comparison identifies the original geometric kernels. -/
theorem constantStageSourceGroupEquiv_geometricKernel :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    (πs).toMonoidHom.ker.map (T).toMonoidHom = (πy).toMonoidHom.ker := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (constantStageSourceGroupEquiv_arithmetic k κ Ω f n a).trans ha
  · intro hg
    refine ⟨(T).symm g, ?_, (T).apply_symm_apply g⟩
    have h := constantStageSourceGroupEquiv_arithmetic k κ Ω f n ((T).symm g)
    rw [(T).apply_symm_apply] at h
    exact h.symm.trans hg

local notation "hT" => constantStageSourceGroupEquiv_geometricKernel k κ Ω f n

/-- The actual native source group has the topology transported by its proved selected-point
comparison. -/
theorem constantStageSource_isTopologicalGroup :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    IsTopologicalGroup π₁ᵉᵗ(s) := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
  exact Topology.IsInducing.isTopologicalGroup T (T).toHomeomorph.isInducing

attribute [local instance] constantStageSource_isTopologicalGroup

/-- The mixed quotients in the actual native and selected coordinates. -/
def constantStageSourceMixedEquiv :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)) :=
      constantStageSource_isTopologicalGroup k κ Ω f n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)) :=
      constantCoverTopologicalGroup k κ E f x
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    let _ : CompactSpace (πs).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πs
    let _ : CompactSpace (πy).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πy
    ∀ (sigma : Set ℕ),
    ArithmeticQuotient sigma (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πy).toMonoidHom.ker := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
    nativeTopologicalGroup selectedTopologicalGroup constantGaloisT1
    nativeKernelCompact selectedKernelCompact sigma
  let PN := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)
  let PY := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)
  exact @arithmeticCongr (P := PN) (Q := PY)
    (inferInstance : Group PN) (inferInstance : TopologicalSpace PN) nativeTopologicalGroup
    (inferInstance : Group PY) (inferInstance : TopologicalSpace PY) selectedTopologicalGroup
    sigma (πs).toMonoidHom.ker (πy).toMonoidHom.ker
    nativeKernelCompact selectedKernelCompact T hT
    (MonoidHom.normal_ker (πs).toMonoidHom) (MonoidHom.normal_ker (πy).toMonoidHom)

/-- The native mixed coordinate retains the original finite-field marking. -/
theorem constantStageSourceMixedEquiv_over_base :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)) :=
      constantStageSource_isTopologicalGroup k κ Ω f n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)) :=
      constantCoverTopologicalGroup k κ E f x
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    let _ : CompactSpace (πs).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πs
    let _ : CompactSpace (πy).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πy
    ∀ (sigma : Set ℕ)
        (g : ArithmeticQuotient sigma (πs).toMonoidHom.ker),
    arithmeticProjection sigma πy (constantStageSourceMixedEquiv k κ Ω f n sigma g) =
      arithmeticProjection sigma πs g := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
    nativeTopologicalGroup selectedTopologicalGroup constantGaloisT1
    nativeKernelCompact selectedKernelCompact sigma g
  let PN := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)
  let PY := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)
  exact @arithmeticCongr_over_base (P := PN) (Q := PY) (Γ := Gal(κ/E))
    (inferInstance : Group PN) (inferInstance : TopologicalSpace PN) nativeTopologicalGroup
    (inferInstance : Group PY) (inferInstance : TopologicalSpace PY) selectedTopologicalGroup
    (inferInstance : Group Gal(κ/E)) (inferInstance : TopologicalSpace Gal(κ/E))
    sigma πs πy nativeKernelCompact selectedKernelCompact T hT
    (constantStageSourceGroupEquiv_arithmetic k κ Ω f n) g

/-- The entire first quotient in the same actual source coordinates. -/
def constantStageSourceFirstEquiv :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    ArithmeticFirstQuotient (πs).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (πy).toMonoidHom.ker := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
  have nativeTopologicalGroup : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)) :=
    constantStageSource_isTopologicalGroup k κ Ω f n
  have selectedTopologicalGroup : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)) :=
    constantCoverTopologicalGroup k κ E f x
  have : T1Space Gal(κ/E) :=
    constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
  have nativeKernelCompact : CompactSpace (πs).toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πs
  let PN := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)
  let PY := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)
  exact @arithmeticFirstCongr (P := PN) (Q := PY)
    (inferInstance : Group PN) (inferInstance : TopologicalSpace PN) nativeTopologicalGroup
    (πs).toMonoidHom.ker nativeKernelCompact
    (MonoidHom.normal_ker (πs).toMonoidHom) (inferInstance : T2Space PN)
    (inferInstance : Group PY) (inferInstance : TopologicalSpace PY) selectedTopologicalGroup
    (inferInstance : T2Space PY) (πy).toMonoidHom.ker
    (MonoidHom.normal_ker (πy).toMonoidHom) T hT

/-- The first source comparison keeps each original representative. -/
theorem constantStageSourceFirstEquiv_mk :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    ∀ (g : π₁ᵉᵗ(s)),
    constantStageSourceFirstEquiv k κ Ω f n
        (arithmeticFirstMk (πs).toMonoidHom.ker g) =
      arithmeticFirstMk (πy).toMonoidHom.ker (T g) := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure g
  exact
    rfl

/-- The native mixed comparison preserves the full first projection. -/
theorem constantStageSourceMixedEquiv_firstProjection :
    let _ : Algebra k U.functionField := f.functionFieldAlgebra
    let _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let _ : IsScalarTower k U.functionField Ω :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)) :=
      constantStageSource_isTopologicalGroup k κ Ω f n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)) :=
      constantCoverTopologicalGroup k κ E f x
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    let _ : CompactSpace (πs).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πs
    let _ : CompactSpace (πy).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πy
    ∀ (sigma : Set ℕ)
        (g : ArithmeticQuotient sigma (πs).toMonoidHom.ker),
    firstProjection (πy).toMonoidHom.ker sigma
        (constantStageSourceMixedEquiv k κ Ω f n sigma g) =
      constantStageSourceFirstEquiv k κ Ω f n
        (firstProjection (πs).toMonoidHom.ker sigma g) := by
  intro baseAlgebra closureAlgebra closureTower stageSuppliedSepClosure
    nativeTopologicalGroup selectedTopologicalGroup constantGaloisT1
    nativeKernelCompact selectedKernelCompact sigma g
  let PN := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) s)
  let PY := Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f) y)
  exact @arithmeticCongr_firstProjection (P := PN) (Q := PY)
    (inferInstance : Group PN) (inferInstance : TopologicalSpace PN) nativeTopologicalGroup
    (inferInstance : Group PY) (inferInstance : TopologicalSpace PY) selectedTopologicalGroup
    sigma (πs).toMonoidHom.ker (πy).toMonoidHom.ker
    nativeKernelCompact selectedKernelCompact T hT
    (MonoidHom.normal_ker (πs).toMonoidHom) (MonoidHom.normal_ker (πy).toMonoidHom)
    (inferInstance : T2Space PN) (inferInstance : T2Space PY) g

end SingleStage

section TwoStages

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U₁ U₂ : Scheme}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
  [GeometricallyConnected f₁] [GeometricallyIntegral f₁]
  [GeometricallyConnected f₂] [GeometricallyIntegral f₂]

variable [Algebra (RatFunc k) U₁.functionField]
  [let : Algebra k U₁.functionField := f₁.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField] [FunctionField k U₁.functionField]
  [Algebra (RatFunc k) U₂.functionField]
  [let : Algebra k U₂.functionField := f₂.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField] [FunctionField k U₂.functionField]
  (n : ℕ) [NeZero n] (sigma : Set ℕ)

local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L₁" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₁.functionField Ω₁
    n))
local notation "L₂" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₂.functionField Ω₂
    n))
local notation "fE₁" => Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁
local notation "fE₂" => Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂
local notation "p₁" => constantDegreeStageGenericSource k κ Ω₁ f₁ n
local notation "p₂" => constantDegreeStageGenericSource k κ Ω₂ f₂ n
local notation "x₁" => U₁.genericExtensionMorphism Ω₁
local notation "x₂" => U₂.genericExtensionMorphism Ω₂
local notation "y₁" => arithmeticConstantFieldLift k E κ f₁ x₁
local notation "y₂" => arithmeticConstantFieldLift k E κ f₂ x₂
local notation "s₁" => ξ L₁ (SeparableClosure L₁) ≫ p₁
local notation "s₂" => ξ L₂ (SeparableClosure L₂) ≫ p₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ x₂
local notation "πN₁" => arithmeticFundamentalGroupHom E κ fE₁ s₁
local notation "πN₂" => arithmeticFundamentalGroupHom E κ fE₂ s₂
local notation "πE₁" => arithmeticFundamentalGroupHom E κ fE₁ y₁
local notation "πE₂" => arithmeticFundamentalGroupHom E κ fE₂ y₂
local notation "G" => constantDegreeOpenNormal k κ n
local notation "a" => constantDegreeGaloisEquiv k κ n
local notation "ha" => constantDegreeGaloisEquiv_apply k κ n

variable (e :
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : CompactSpace
        (arithmeticFundamentalGroupHom k κ f₁
          (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker
        (arithmeticFundamentalGroupHom k κ f₁ (U₁.genericExtensionMorphism Ω₁))
    let _ : CompactSpace
        (arithmeticFundamentalGroupHom k κ f₂
          (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker
        (arithmeticFundamentalGroupHom k κ f₂ (U₂.genericExtensionMorphism Ω₂))
    ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom k κ f₁
          (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom k κ f₂
          (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he :
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : CompactSpace
        (arithmeticFundamentalGroupHom k κ f₁
          (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker
        (arithmeticFundamentalGroupHom k κ f₁ (U₁.genericExtensionMorphism Ω₁))
    let _ : CompactSpace
        (arithmeticFundamentalGroupHom k κ f₂
          (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker
        (arithmeticFundamentalGroupHom k κ f₂ (U₂.genericExtensionMorphism Ω₂))
    ∀ z, arithmeticProjection sigma
        (arithmeticFundamentalGroupHom k κ f₂ (U₂.genericExtensionMorphism Ω₂)) (e z) =
      arithmeticProjection sigma
        (arithmeticFundamentalGroupHom k κ f₁ (U₁.genericExtensionMorphism Ω₁)) z)

local notation "eE" => constantCoverMarkedEquiv
  k κ E f₁ f₂ x₁ x₂ (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha sigma e he
local notation "heE" => constantCoverMarkedEquiv_over_base
  k κ E f₁ f₂ x₁ x₂ (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha sigma e he
local notation "C₁" => constantStageSourceMixedEquiv k κ Ω₁ f₁ n sigma
local notation "C₂" => constantStageSourceMixedEquiv k κ Ω₂ f₂ n sigma
local notation "A₁" => constantStageSourceFirstEquiv k κ Ω₁ f₁ n
local notation "A₂" => constantStageSourceFirstEquiv k κ Ω₂ f₂ n
local notation "T₁" => constantStageSourceGroupEquiv k κ Ω₁ f₁ n
local notation "T₂" => constantStageSourceGroupEquiv k κ Ω₂ f₂ n
local notation "H₁" => constantStageSourcePreimageEquiv k κ Ω₁ f₁ n
local notation "H₂" => constantStageSourcePreimageEquiv k κ Ω₂ f₂ n
local notation "φ₁" => constantCoverFirstQuotientEquiv k κ E f₁ x₁
  (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha
local notation "φ₂" => constantCoverFirstQuotientEquiv k κ E f₂ x₂
  (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha

/-- The same original marked map on the native actual degree stages. -/
def constantStageMarkedEquiv
    (e :
      let _ : T1Space Gal(κ/k) :=
        constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
      let _ : CompactSpace (π₁).toMonoidHom.ker :=
        ProCGroups.ContinuousMonoidHom.compactSpace_ker π₁
      let _ : CompactSpace (π₂).toMonoidHom.ker :=
        ProCGroups.ContinuousMonoidHom.compactSpace_ker π₂
      ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he :
      let _ : T1Space Gal(κ/k) :=
        constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
      let _ : CompactSpace (π₁).toMonoidHom.ker :=
        ProCGroups.ContinuousMonoidHom.compactSpace_ker π₁
      let _ : CompactSpace (π₂).toMonoidHom.ker :=
        ProCGroups.ContinuousMonoidHom.compactSpace_ker π₂
      ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    let _ : Algebra k U₁.functionField := f₁.functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := f₂.functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) s₁)) :=
      constantStageSource_isTopologicalGroup k κ Ω₁ f₁ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) s₂)) :=
      constantStageSource_isTopologicalGroup k κ Ω₂ f₂ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) y₁)) :=
      constantCoverTopologicalGroup k κ E f₁ x₁
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) y₂)) :=
      constantCoverTopologicalGroup k κ E f₂ x₂
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    ArithmeticQuotient sigma (πN₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (πN₂).toMonoidHom.ker := by
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseGaloisT1 firstNativeTopology
    secondNativeTopology firstSelectedTopology secondSelectedTopology constantGaloisT1
  let QN₁ := ArithmeticQuotient sigma (πN₁).toMonoidHom.ker
  let QN₂ := ArithmeticQuotient sigma (πN₂).toMonoidHom.ker
  let QE₁ := ArithmeticQuotient sigma (πE₁).toMonoidHom.ker
  let QE₂ := ArithmeticQuotient sigma (πE₂).toMonoidHom.ker
  let native₁ : QN₁ ≃ₜ* QE₁ := C₁
  let native₂ : QN₂ ≃ₜ* QE₂ := C₂
  let selected : QE₁ ≃ₜ* QE₂ :=
    constantCoverMarkedEquiv k κ E f₁ f₂ x₁ x₂
      (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha sigma e he
  exact native₁.trans (selected.trans native₂.symm)

local notation "eN" => constantStageMarkedEquiv k κ Ω₁ Ω₂ f₁ f₂ n sigma e he

/-- The native stage map is the actual selected constant-cover map in
the specified point coordinates. -/
theorem constantStageMarkedEquiv_comparison :
    let nativeMarked := eN
    let _ : Algebra k U₁.functionField := f₁.functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := f₂.functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) s₁)) :=
      constantStageSource_isTopologicalGroup k κ Ω₁ f₁ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) s₂)) :=
      constantStageSource_isTopologicalGroup k κ Ω₂ f₂ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) y₁)) :=
      constantCoverTopologicalGroup k κ E f₁ x₁
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) y₂)) :=
      constantCoverTopologicalGroup k κ E f₂ x₂
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    ∀ (z : ArithmeticQuotient sigma (πN₁).toMonoidHom.ker),
    C₂ (nativeMarked z) = eE (C₁ z) := by
  intro nativeMarked firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseGaloisT1 firstNativeTopology
    secondNativeTopology firstSelectedTopology secondSelectedTopology constantGaloisT1 z
  let nativeTarget := C₂
  let nativeSource := C₁
  let selectedMarked := eE
  let selectedValue := selectedMarked (nativeSource z)
  have comparison := @ContinuousMulEquiv.apply_symm_apply _ _ (_) (_) (_) (_)
    nativeTarget selectedValue
  exact comparison
/-- The native stage map retains the original finite-constant marking. -/
theorem constantStageMarkedEquiv_over_base :
    let nativeMarked := eN
    let _ : Algebra k U₁.functionField := f₁.functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := f₂.functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) s₁)) :=
      constantStageSource_isTopologicalGroup k κ Ω₁ f₁ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) s₂)) :=
      constantStageSource_isTopologicalGroup k κ Ω₂ f₂ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) y₁)) :=
      constantCoverTopologicalGroup k κ E f₁ x₁
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) y₂)) :=
      constantCoverTopologicalGroup k κ E f₂ x₂
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    ∀ (z : ArithmeticQuotient sigma (πN₁).toMonoidHom.ker),
    arithmeticProjection sigma πN₂ (nativeMarked z) = arithmeticProjection sigma πN₁ z := by
  intro nativeMarked firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseGaloisT1 firstNativeTopology
    secondNativeTopology firstSelectedTopology secondSelectedTopology constantGaloisT1 z
  calc
    arithmeticProjection sigma πN₂ (eN z) = arithmeticProjection sigma πE₂ (C₂ (eN z)) :=
      (constantStageSourceMixedEquiv_over_base k κ Ω₂ f₂ n sigma (eN z)).symm
    _ = arithmeticProjection sigma πE₂ (eE (C₁ z)) :=
      congrArg (arithmeticProjection sigma πE₂)
        (constantStageMarkedEquiv_comparison k κ Ω₁ Ω₂ f₁ f₂ n sigma e he z)
    _ = arithmeticProjection sigma πE₁ (C₁ z) := heE (C₁ z)
    _ = arithmeticProjection sigma πN₁ z :=
      constantStageSourceMixedEquiv_over_base k κ Ω₁ f₁ n sigma z
local notation "heN" => constantStageMarkedEquiv_over_base k κ Ω₁ Ω₂ f₁ f₂ n sigma e he
local notation "eN₁" => firstEquivOfMarked sigma πN₁ πN₂ eN heN
local notation "eE₁" => firstEquivOfMarked sigma πE₁ πE₂ eE heE
local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he

/-- The full native first map is the same actual selected-cover first map. -/
theorem constantStageMarkedEquiv_first_selected :
    let nativeMarked := eN
    let nativeMarkedOverBase := heN
    let _ : Algebra k U₁.functionField := f₁.functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := f₂.functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) s₁)) :=
      constantStageSource_isTopologicalGroup k κ Ω₁ f₁ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) s₂)) :=
      constantStageSource_isTopologicalGroup k κ Ω₂ f₂ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) y₁)) :=
      constantCoverTopologicalGroup k κ E f₁ x₁
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) y₂)) :=
      constantCoverTopologicalGroup k κ E f₂ x₂
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    ∀ (z : ArithmeticFirstQuotient (πN₁).toMonoidHom.ker),
    A₂ (firstEquivOfMarked sigma πN₁ πN₂ nativeMarked nativeMarkedOverBase z) =
      eE₁ (A₁ z) := by
  intro nativeMarked nativeMarkedOverBase
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseGaloisT1 firstNativeTopology
    secondNativeTopology firstSelectedTopology secondSelectedTopology constantGaloisT1
  have projectionSurjective := firstProjection_surjective (πN₁).toMonoidHom.ker sigma
  refine projectionSurjective.forall.mpr ?_
  intro w
  have nativeProjection := firstEquivOfMarked_firstProjection sigma πN₁ πN₂
    nativeMarked nativeMarkedOverBase w
  have targetCoordinate :=
    constantStageSourceMixedEquiv_firstProjection k κ Ω₂ f₂ n sigma (nativeMarked w)
  have selectedComparison :=
    constantStageMarkedEquiv_comparison k κ Ω₁ Ω₂ f₁ f₂ n sigma e he w
  have selectedProjection :=
    firstEquivOfMarked_firstProjection sigma πE₁ πE₂ eE heE (C₁ w)
  have sourceCoordinate :=
    constantStageSourceMixedEquiv_firstProjection k κ Ω₁ f₁ n sigma w
  have result := (congrArg A₂ nativeProjection).trans
    (targetCoordinate.symm.trans
      ((congrArg (firstProjection (πE₂).toMonoidHom.ker sigma) selectedComparison).trans
        (selectedProjection.symm.trans (congrArg eE₁ sourceCoordinate))))
  dsimp (config := { instances := true }) only
    [firstBaseAlgebra, secondBaseAlgebra] at result ⊢
  exact result
/-- The native first map retains the restriction of the same original
entire first quotient to the actual constant subgroup. -/
theorem constantStageMarkedEquiv_first :
    let nativeMarked := eN
    let nativeMarkedOverBase := heN
    let _ : Algebra k U₁.functionField := f₁.functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := f₂.functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) s₁)) :=
      constantStageSource_isTopologicalGroup k κ Ω₁ f₁ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) s₂)) :=
      constantStageSource_isTopologicalGroup k κ Ω₂ f₂ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) y₁)) :=
      constantCoverTopologicalGroup k κ E f₁ x₁
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) y₂)) :=
      constantCoverTopologicalGroup k κ E f₂ x₂
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    ∀ (z : ArithmeticFirstQuotient (πN₁).toMonoidHom.ker),
    φ₂ (A₂ (firstEquivOfMarked sigma πN₁ πN₂ nativeMarked nativeMarkedOverBase z)) =
      arithmeticPreimageEquiv e₁ he₁ (OpenNormalSubgroup.toOpenSubgroup G) (φ₁ (A₁ z)) := by
  intro nativeMarked nativeMarkedOverBase
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseGaloisT1 firstNativeTopology
    secondNativeTopology firstSelectedTopology secondSelectedTopology constantGaloisT1 z
  have selectedSquare :=
    constantStageMarkedEquiv_first_selected k κ Ω₁ Ω₂ f₁ f₂ n sigma e he z
  have liftedSquare := congrArg φ₂ selectedSquare
  have originalSquare := constantCoverMarkedEquiv_first
    k κ E f₁ f₂ x₁ x₂ (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha sigma e he (A₁ z)
  exact liftedSquare.trans originalSquare
/-- The native stage abelian map is the original arithmetic-subgroup
map extracted from that same original first quotient. This is the
coordinate used by transfer between any two actual constant stages. -/
theorem constantStageMarkedEquiv_abelian :
    let nativeMarked := eN
    let nativeMarkedOverBase := heN
    let _ : Algebra k U₁.functionField := f₁.functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := f₂.functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : T1Space Gal(κ/k) :=
      constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) s₁)) :=
      constantStageSource_isTopologicalGroup k κ Ω₁ f₁ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) s₂)) :=
      constantStageSource_isTopologicalGroup k κ Ω₂ f₂ n
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁) y₁)) :=
      constantCoverTopologicalGroup k κ E f₁ x₁
    let _ : IsTopologicalGroup (Aut (fiber
      (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂) y₂)) :=
      constantCoverTopologicalGroup k κ E f₂ x₂
    let _ : T1Space Gal(κ/E) :=
      constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
    ∀ (z : TopologicalAbelianization π₁ᵉᵗ(s₁)),
    TopologicalAbelianization.congr H₂
        (arithmeticAbelianEquivOfMarked sigma πN₁ πN₂ nativeMarked nativeMarkedOverBase z) =
      arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂ e₁ he₁ G
        (TopologicalAbelianization.congr H₁ z) := by
  intro nativeMarked nativeMarkedOverBase
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseGaloisT1 firstNativeTopology
    secondNativeTopology firstSelectedTopology secondSelectedTopology constantGaloisT1
  let nativeFirst :=
    firstEquivOfMarked sigma πN₁ πN₂ nativeMarked nativeMarkedOverBase
  have representativeSquare
      (g : π₁ᵉᵗ(s₁)) (h : π₁ᵉᵗ(s₂))
      (hh : nativeFirst (arithmeticFirstMk (πN₁).toMonoidHom.ker g) =
        arithmeticFirstMk (πN₂).toMonoidHom.ker h) :
      e₁ (arithmeticFirstMk (π₁).toMonoidHom.ker (H₁ g).val) =
        arithmeticFirstMk (π₂).toMonoidHom.ker (H₂ h).val := by
    have hfirst := constantStageMarkedEquiv_first k κ Ω₁ Ω₂ f₁ f₂ n sigma e he
      (arithmeticFirstMk (πN₁).toMonoidHom.ker g)
    have nativeRepresentative := congrArg
      (fun q : ArithmeticFirstQuotient (πN₂).toMonoidHom.ker => φ₂ (A₂ q)) hh
    have secondSourceRepresentative :=
      constantStageSourceFirstEquiv_mk k κ Ω₂ f₂ n h
    have firstSourceRepresentative :=
      constantStageSourceFirstEquiv_mk k κ Ω₁ f₁ n g
    have leftRepresentative := congrArg φ₂ secondSourceRepresentative
    have rightRepresentative := congrArg
      (fun q : ArithmeticFirstQuotient (πE₁).toMonoidHom.ker =>
        arithmeticPreimageEquiv e₁ he₁ (OpenNormalSubgroup.toOpenSubgroup G) (φ₁ q))
      firstSourceRepresentative
    dsimp (config := { instances := true }) only
      [nativeFirst, firstBaseAlgebra, secondBaseAlgebra]
      at hfirst nativeRepresentative leftRepresentative rightRepresentative
    have transportedFirst := leftRepresentative.symm.trans
      (nativeRepresentative.symm.trans (hfirst.trans rightRepresentative))
    have hliteral := congrArg (fun x : arithmeticPreimage
      (arithmeticFirstProjection π₂) (OpenNormalSubgroup.toOpenSubgroup G) => x.val)
      transportedFirst
    have restrictedCoordinate := arithmeticPreimageEquiv_coe
      (π := arithmeticFirstProjection π₁) (π' := arithmeticFirstProjection π₂)
      e₁ he₁ (OpenNormalSubgroup.toOpenSubgroup G)
      (φ₁ (arithmeticFirstMk (πE₁).toMonoidHom.ker (T₁ g)))
    have firstCoverCoordinate := constantCoverFirstQuotientEquiv_apply_mk
      k κ E f₁ x₁ (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha (T₁ g)
    have secondCoverCoordinate := constantCoverFirstQuotientEquiv_apply_mk
      k κ E f₂ x₂ (OpenNormalSubgroup.toOpenSubgroup G) rfl a ha (T₂ h)
    have firstNativeCoordinate := congrArg
      (arithmeticFirstMk (π₁).toMonoidHom.ker)
      (constantStageSourcePreimageEquiv_coe k κ Ω₁ f₁ n g)
    have secondNativeCoordinate := congrArg
      (arithmeticFirstMk (π₂).toMonoidHom.ker)
      (constantStageSourcePreimageEquiv_coe k κ Ω₂ f₂ n h)
    dsimp (config := { instances := true }) only
      [firstBaseAlgebra, secondBaseAlgebra]
      at hliteral restrictedCoordinate firstCoverCoordinate secondCoverCoordinate
        firstNativeCoordinate secondNativeCoordinate
    have firstRepresentativeCoordinate := firstCoverCoordinate.trans firstNativeCoordinate.symm
    have secondRepresentativeCoordinate := secondCoverCoordinate.trans secondNativeCoordinate.symm
    have markedRepresentativeCoordinate := congrArg e₁ firstRepresentativeCoordinate
    dsimp (config := { instances := true }) only
      [firstBaseAlgebra, secondBaseAlgebra] at markedRepresentativeCoordinate ⊢
    exact
      (hliteral.trans (restrictedCoordinate.trans markedRepresentativeCoordinate)).symm.trans
        secondRepresentativeCoordinate
  have result := abelianPreimageSquare_of_firstRepresentatives
    π₁ π₂ e₁ he₁ G (πN₁).toMonoidHom.ker (πN₂).toMonoidHom.ker
    nativeFirst H₁ H₂ representativeSquare
  dsimp (config := { instances := true }) only
    [arithmeticAbelianEquivOfMarked, nativeFirst, firstBaseAlgebra, secondBaseAlgebra] at result ⊢
  exact result
end TwoStages

end AnabelianGeometry.FiniteField.ArithmeticSection
