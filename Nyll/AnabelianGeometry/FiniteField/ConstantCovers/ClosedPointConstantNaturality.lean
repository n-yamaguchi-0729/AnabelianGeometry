/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalMarkedConstantCover
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalConstantCoverQuotients
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldGeometricCriterion
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverNormalizationPoints
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSeparatedness
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Basic.ExistsUnique
public import Batteries.Logic
public import Init.Classical

/-!
# Closed-point reconstruction commutes with the actual finite constant covers

The common-source normalization equivalence restricts to every original
closed first-cover point. The independently reconstructed point bijection
on an actual finite constant cover agrees with the transported original
bijection: both have the same literal decomposition groups, and separatedness
on that actual cover identifies the points.

The comparison retains the given marked map through the native first-group
square, and provides decomposition preservation, equivariance, and the
closed-point naturality square simultaneously. Interior and boundary points,
including all nonrational original centers, use this same construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

private local instance connectedLeftIntegral
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

section PointEquivalence

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C U : Scheme} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : C ⟶ Spec (.of k)) [GeometricallyConnected c]
  (j : U ⟶ C) [IsOpenImmersion j] [GeometricallyConnected (j ≫ c)]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (t : κ), a σ t = (σ : Gal(κ/k)) t)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
local notation "W" => CategoryTheory.Functor.obj (pullback (j ≫ c))
  (originalConstantFieldCover k E)
local notation "fE" => Limits.pullback.fst
  (CategoryTheory.Comma.hom (CategoryTheory.MorphismProperty.Comma.toComma
    (originalConstantFieldCover k E))) (j ≫ c)
local notation "jE" => constantBaseChangeOpen k E c j

/-- The actual finite-constant point equivalence restricts to all original
closed points, with no condition on their residue degree or open incidence. -/
def constantCoverClosedPointEquiv :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    FirstCoverClosedPoint j Ω π ≃ FirstCoverClosedPoint jE Ω
      (arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)) := by
  intro instFL instLΩ towerFLΩ instSep
  let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
  let eX : FirstCoverNormalizationPoint j Ω π ≃
      FirstCoverNormalizationPoint (U := (W).left) jE Ω πE :=
    constantCoverFirstNormalizationPointEquiv k κ Ω c j E G hfix a ha
  have hpoint (x : FirstCoverNormalizationPoint j Ω π) :
      IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C) ↔
      IsClosed ({firstCoverNormalizationBase (U := (W).left) jE Ω πE (eX x)} :
        Set (constantBaseChangeCompactification k E c)) :=
    constantCoverFirstNormalizationPointEquiv_closed_iff k κ Ω c j E G hfix a ha x
  refine
    { toFun := fun x => ⟨eX x.val, (hpoint x.val).mp x.property⟩
      invFun := fun y => ⟨eX.symm y.val, ?_⟩
      left_inv := fun x => Subtype.ext (eX.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (eX.apply_symm_apply y.val) }
  apply (hpoint (eX.symm y.val)).mpr
  exact (congrArg
    (fun z : FirstCoverNormalizationPoint (U := (W).left) jE Ω πE =>
      IsClosed ({firstCoverNormalizationBase (U := (W).left) jE Ω πE z} :
        Set (constantBaseChangeCompactification k E c)))
    (eX.apply_symm_apply y.val)).mpr y.property

omit [IsIntegral C] [IsNormalIntegral C] [GeometricallyConnected c] in
/-- The closed-point equivalence retains the original action through the
actual covering first-group inclusion. -/
theorem constantCoverClosedPointEquiv_smul :
    let : Algebra U.functionField (W).left.functionField := finiteEtaleFunctionFieldAlgebra W
    let := constantCoverGenericFieldAlgebra k κ Ω (j ≫ c) E
    let := constantCover_genericField_isScalarTower k κ Ω (j ≫ c) E
    let := constantCover_isSepClosure k κ Ω (j ≫ c) E
    let πE := arithmeticFundamentalGroupHom E κ fE ((W).left.genericExtensionMorphism Ω)
    let _ : MulAction (ArithmeticFirstQuotient πE.toMonoidHom.ker)
        (FirstCoverClosedPoint (U := (W).left) jE Ω πE) :=
      firstCoverClosedPointAction (U := (W).left) jE Ω πE
    let φ := constantCoverGenericFirstQuotientEquiv k κ Ω (j ≫ c) E G hfix a ha
    let eX : FirstCoverClosedPoint j Ω π ≃
        FirstCoverClosedPoint (U := (W).left) jE Ω πE :=
      constantCoverClosedPointEquiv k κ Ω c j E G hfix a ha
    ∀ (γ : ArithmeticFirstQuotient πE.toMonoidHom.ker) (x : FirstCoverClosedPoint j Ω π),
      eX ((φ γ : ArithmeticFirstQuotient (π).toMonoidHom.ker) • x) = γ • eX x := by
  intro instFL instLΩ towerFLΩ instSep πE actionE φ eX γ x
  apply Subtype.ext
  exact constantCoverFirstNormalizationPointEquiv_smul k κ Ω c j E G hfix a ha γ x.val

end PointEquivalence

private local instance geometricallyIntegralConnected
    {K : Type} [Field K] {X : Scheme}
    (c : X ⟶ Spec (.of K)) [GeometricallyIntegral c] : GeometricallyConnected c := by
  constructor
  intro L instL v Z fst snd h
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral v fst snd h
  infer_instance

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (E : IntermediateField k κ) [Finite E] [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (t : κ), a σ t = (σ : Gal(κ/k)) t)
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ δ, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e δ) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) δ)
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he
local notation "f" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The independently reconstructed bijection on every actual finite
constant cover commutes with the original closed-point bijection. The same
native marked cover map supplies its first-group square, exact decomposition
preservation, and equivariance; none is a premise of this naturality theorem. -/
theorem exists_constantCoverClosedReconstruction_natural :
    let _noethC₁ : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethC₂ : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noeth₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noeth₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let W₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
    let W₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
    let _algF₁ : Algebra U₁.functionField W₁.left.functionField :=
      finiteEtaleFunctionFieldAlgebra W₁
    let _algF₂ : Algebra U₂.functionField W₂.left.functionField :=
      finiteEtaleFunctionFieldAlgebra W₂
    let _algΩ₁ : Algebra W₁.left.functionField Ω₁ :=
      constantCoverGenericFieldAlgebra k κ Ω₁ (j₁ ≫ c₁) E
    let _algΩ₂ : Algebra W₂.left.functionField Ω₂ :=
      constantCoverGenericFieldAlgebra k κ Ω₂ (j₂ ≫ c₂) E
    let _tower₁ : IsScalarTower U₁.functionField W₁.left.functionField Ω₁ :=
      constantCover_genericField_isScalarTower k κ Ω₁ (j₁ ≫ c₁) E
    let _tower₂ : IsScalarTower U₂.functionField W₂.left.functionField Ω₂ :=
      constantCover_genericField_isScalarTower k κ Ω₂ (j₂ ≫ c₂) E
    let _sep₁ : IsSepClosure W₁.left.functionField Ω₁ :=
      constantCover_isSepClosure k κ Ω₁ (j₁ ≫ c₁) E
    let _sep₂ : IsSepClosure W₂.left.functionField Ω₂ :=
      constantCover_isSepClosure k κ Ω₂ (j₂ ≫ c₂) E
    let jE₁ := constantBaseChangeOpen k E c₁ j₁
    let jE₂ := constantBaseChangeOpen k E c₂ j₂
    let fE₁ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₁ ≫ c₁)
    let fE₂ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₂ ≫ c₂)
    let πE₁ := arithmeticFundamentalGroupHom E κ fE₁ (W₁.left.genericExtensionMorphism Ω₁)
    let πE₂ := arithmeticFundamentalGroupHom E κ fE₂ (W₂.left.genericExtensionMorphism Ω₂)
    let _constantGaloisT1 : T1Space Gal(κ/E) := by
      have : Algebra.IsSeparable E κ := (inferInstance : IsSepClosure E κ).separable
      have : Algebra.IsIntegral E κ := ⟨Algebra.IsSeparable.isIntegral E⟩
      have : T2Space Gal(κ/E) := krullTopology_t2 (K := E) (L := κ)
      exact T2Space.t1Space
    let _firstNativeKernelCompact : CompactSpace πE₁.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₁
    let _secondNativeKernelCompact : CompactSpace πE₂.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₂
    let _ : MulAction (ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πE₁) :=
      firstCoverNormalizationPointAction (U := W₁.left) jE₁ Ω₁ πE₁
    let _ : MulAction (ArithmeticFirstQuotient πE₂.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πE₂) :=
      firstCoverNormalizationPointAction (U := W₂.left) jE₂ Ω₂ πE₂
    let _ : MulAction (ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
        (FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πE₁) :=
      firstCoverClosedPointAction (U := W₁.left) jE₁ Ω₁ πE₁
    let _ : MulAction (ArithmeticFirstQuotient πE₂.toMonoidHom.ker)
        (FirstCoverClosedPoint (U := W₂.left) jE₂ Ω₂ πE₂) :=
      firstCoverClosedPointAction (U := W₂.left) jE₂ Ω₂ πE₂
    let eX₁ : FirstCoverClosedPoint j₁ Ω₁ π₁ ≃
        FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πE₁ :=
      constantCoverClosedPointEquiv k κ Ω₁ c₁ j₁ E G hfix a ha
    let eX₂ : FirstCoverClosedPoint j₂ Ω₂ π₂ ≃
        FirstCoverClosedPoint (U := W₂.left) jE₂ Ω₂ πE₂ :=
      constantCoverClosedPointEquiv k κ Ω₂ c₂ j₂ E G hfix a ha
    ∃ (eE : ArithmeticQuotient sigma πE₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πE₂.toMonoidHom.ker)
      (heE : ∀ δ, arithmeticProjection sigma πE₂ (eE δ) = arithmeticProjection sigma πE₁ δ)
      (F : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πE₁ ≃
        FirstCoverClosedPoint (U := W₂.left) jE₂ Ω₂ πE₂),
      let eE₁ : ArithmeticFirstQuotient πE₁.toMonoidHom.ker ≃ₜ*
          ArithmeticFirstQuotient πE₂.toMonoidHom.ker :=
        firstEquivOfMarked sigma πE₁ πE₂ eE heE
      (∀ δ, constantCoverGenericFirstQuotientEquiv k κ Ω₂ (j₂ ≫ c₂) E G hfix a ha
          (eE₁ δ) =
        arithmeticPreimageEquiv e₁ he₁ G
          (constantCoverGenericFirstQuotientEquiv k κ Ω₁ (j₁ ≫ c₁) E G hfix a ha δ)) ∧
      (∀ z, (MulAction.stabilizer (ArithmeticFirstQuotient πE₁.toMonoidHom.ker) z.val).map
          eE₁.toMonoidHom =
        MulAction.stabilizer (ArithmeticFirstQuotient πE₂.toMonoidHom.ker) (F z).val) ∧
      (∀ (γ : ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
        (z : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πE₁),
        F (γ • z) = eE₁ γ • F z) ∧
      ∀ x : FirstCoverClosedPoint j₁ Ω₁ π₁,
        F (eX₁ x) = eX₂ (f x) := by
  intro _noethC₁ _noethC₂ _noeth₁ _noeth₂ W₁ W₂ _algF₁ _algF₂ _algΩ₁ _algΩ₂
    _tower₁ _tower₂ _sep₁ _sep₂ jE₁ jE₂ fE₁ fE₂ πE₁ πE₂
    constantGaloisT1 firstNativeKernelCompact secondNativeKernelCompact
    actionN₁ actionN₂ actionC₁ actionC₂
    eX₁ eX₂
  let : Fintype E := Fintype.ofFinite E
  have : CharP E q := charP_of_injective_algebraMap (algebraMap k E).injective q
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  have : IsAffineHom (show W₁.left ⟶ U₁ from W₁.hom) :=
    (show IsFiniteEtale W₁.hom from W₁.2).toIsFinite.toIsAffineHom
  have : IsAffineHom (show W₂.left ⟶ U₂ from W₂.hom) :=
    (show IsFiniteEtale W₂.hom from W₂.2).toIsFinite.toIsAffineHom
  have : IsAffine W₁.left := isAffine_of_isAffineHom (X := W₁.left) (Y := U₁) W₁.hom
  have : IsAffine W₂.left := isAffine_of_isAffineHom (X := W₂.left) (Y := U₂) W₂.hom
  have : SmoothOfRelativeDimension 1 cE₁ := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.fst (originalConstantFieldCover k E).hom c₁))
  have : SmoothOfRelativeDimension 1 cE₂ := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.fst (originalConstantFieldCover k E).hom c₂))
  have : GeometricallyIntegral cE₁ := inferInstanceAs
    (GeometricallyIntegral (Limits.pullback.fst (originalConstantFieldCover k E).hom c₁))
  have : GeometricallyIntegral cE₂ := inferInstanceAs
    (GeometricallyIntegral (Limits.pullback.fst (originalConstantFieldCover k E).hom c₂))
  have hbase₁ : jE₁ ≫ cE₁ = fE₁ := constantBaseChangeOpen_structure k E c₁ j₁
  have hbase₂ : jE₂ ≫ cE₂ = fE₂ := constantBaseChangeOpen_structure k E c₂ j₂
  have hconnected₁ : GeometricallyConnected fE₁ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @GeometricallyConnected))
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j₁ ≫ c₁)).flip
      (inferInstance : GeometricallyConnected (j₁ ≫ c₁))
  have hconnected₂ : GeometricallyConnected fE₂ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme from @GeometricallyConnected))
      (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j₂ ≫ c₂)).flip
      (inferInstance : GeometricallyConnected (j₂ ≫ c₂))
  have : GeometricallyConnected (jE₁ ≫ cE₁) := hbase₁.symm ▸ hconnected₁
  have : GeometricallyConnected (jE₂ ≫ cE₂) := hbase₂.symm ▸ hconnected₂
  have hhyperE₁ := (constantCover_hyperbolic_iff k E κ c₁ j₁).mpr hhyperbolic₁
  have hhyperE₂ := (constantCover_hyperbolic_iff k E κ c₂ j₂).mpr hhyperbolic₂
  have nativeMarked := exists_constantCoverGenericMarkedEquiv_first
    k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) E G hfix a ha sigma e he
  let eE := Classical.choose nativeMarked
  have nativeMarkedSpec := Classical.choose_spec nativeMarked
  have heE := Classical.choose nativeMarkedSpec
  have hfirst := Classical.choose_spec nativeMarkedSpec
  let nativeAt (q₁ : W₁.left ⟶ Spec (.of E)) (q₂ : W₂.left ⟶ Spec (.of E)) : Prop :=
    let πq₁ := arithmeticFundamentalGroupHom E κ q₁ (W₁.left.genericExtensionMorphism Ω₁)
    let πq₂ := arithmeticFundamentalGroupHom E κ q₂ (W₂.left.genericExtensionMorphism Ω₂)
    let _firstKernelCompact : CompactSpace πq₁.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πq₁
    let _secondKernelCompact : CompactSpace πq₂.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πq₂
    let Pq₁ := ArithmeticFirstQuotient πq₁.toMonoidHom.ker
    let Pq₂ := ArithmeticFirstQuotient πq₂.toMonoidHom.ker
    let _ : MulAction Pq₁ (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πq₁) :=
      firstCoverNormalizationPointAction (U := W₁.left) jE₁ Ω₁ πq₁
    let _ : MulAction Pq₂ (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πq₂) :=
      firstCoverNormalizationPointAction (U := W₂.left) jE₂ Ω₂ πq₂
    let _ : MulAction Pq₁ (FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πq₁) :=
      firstCoverClosedPointAction (U := W₁.left) jE₁ Ω₁ πq₁
    let _ : MulAction Pq₂ (FirstCoverClosedPoint (U := W₂.left) jE₂ Ω₂ πq₂) :=
      firstCoverClosedPointAction (U := W₂.left) jE₂ Ω₂ πq₂
    ∀ (e' : ArithmeticQuotient sigma πq₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πq₂.toMonoidHom.ker)
      (he' : ∀ z, arithmeticProjection sigma πq₂ (e' z) =
        arithmeticProjection sigma πq₁ z),
      ∃! F : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πq₁ ≃
          FirstCoverClosedPoint (U := W₂.left) jE₂ Ω₂ πq₂,
        (∀ z : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πq₁,
          (MulAction.stabilizer Pq₁ z.val).map
              (firstEquivOfMarked sigma πq₁ πq₂ e' he').toMonoidHom =
            MulAction.stabilizer Pq₂ (F z).val) ∧
        ∀ (γ : Pq₁) (z : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πq₁),
          F (γ • z) = firstEquivOfMarked sigma πq₁ πq₂ e' he' γ • F z
  have htyped : nativeAt (jE₁ ≫ cE₁) (jE₂ ≫ cE₂) := fun e' he' =>
    exists_unique_firstCoverClosedEquiv_of_markedSigma
      E κ Ω₁ Ω₂ cE₁ cE₂ jE₁ jE₂ sigma p hpSigma q hpq e' he'
      hhyperE₁ hhyperE₂
  have hnative : nativeAt fE₁ fE₂ := (congrArg₂ nativeAt hbase₁ hbase₂).mp htyped
  have nativeReconstruction := hnative eE heE
  let F : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πE₁ ≃
      FirstCoverClosedPoint (U := W₂.left) jE₂ Ω₂ πE₂ :=
    Classical.choose nativeReconstruction
  have hF := (Classical.choose_spec nativeReconstruction).1
  refine ⟨eE, heE, F, ?_⟩
  intro eE₁
  have hFmap (z : FirstCoverClosedPoint jE₁ Ω₁ πE₁) :
      (MulAction.stabilizer (ArithmeticFirstQuotient πE₁.toMonoidHom.ker) z.val).map
          eE₁.toMonoidHom =
        MulAction.stabilizer (ArithmeticFirstQuotient πE₂.toMonoidHom.ker) (F z).val :=
    hF.1 z
  let φ₁ := constantCoverGenericFirstQuotientEquiv k κ Ω₁ (j₁ ≫ c₁) E G hfix a ha
  let φ₂ := constantCoverGenericFirstQuotientEquiv k κ Ω₂ (j₂ ≫ c₂) E G hfix a ha
  let N := eX₁.symm.trans ((f).trans eX₂)
  have hN (γ : ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
      (z : FirstCoverClosedPoint jE₁ Ω₁ πE₁) : N (γ • z) = eE₁ γ • N z := by
    have hr : eX₁.symm (γ • z) =
        (φ₁ γ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) • eX₁.symm z := by
      apply eX₁.injective
      have haction : eX₁
          ((φ₁ γ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) • eX₁.symm z) =
          γ • eX₁ (eX₁.symm z) :=
        constantCoverClosedPointEquiv_smul k κ Ω₁ c₁ j₁ E G hfix a ha γ (eX₁.symm z)
      exact (eX₁.apply_symm_apply (γ • z)).trans
        ((congrArg
          (fun y : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πE₁ => γ • y)
          (eX₁.apply_symm_apply z)).symm.trans haction.symm)
    have hφ : (φ₂ (eE₁ γ) : ArithmeticFirstQuotient (π₂).toMonoidHom.ker) =
        e₁ (φ₁ γ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) :=
      congrArg Subtype.val (hfirst γ)
    have hf : f ((φ₁ γ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) • eX₁.symm z) =
        e₁ (φ₁ γ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) • f (eX₁.symm z) :=
      firstCoverClosedPointMapOfMarkedSigma_smul
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he
        hhyperbolic₁ hhyperbolic₂
        (φ₁ γ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker) (eX₁.symm z)
    change eX₂ (f (eX₁.symm (γ • z))) = eE₁ γ • eX₂ (f (eX₁.symm z))
    exact (congrArg (fun y => eX₂ (f y)) hr).trans
      ((congrArg eX₂ hf).trans
        ((congrArg
          (fun δ : ArithmeticFirstQuotient (π₂).toMonoidHom.ker =>
            eX₂ (δ • f (eX₁.symm z))) hφ.symm).trans
          (constantCoverClosedPointEquiv_smul
            k κ Ω₂ c₂ j₂ E G hfix a ha (eE₁ γ) (f (eX₁.symm z)))))
  have hNstab (z : FirstCoverClosedPoint jE₁ Ω₁ πE₁) :
      (MulAction.stabilizer (ArithmeticFirstQuotient πE₁.toMonoidHom.ker) z.val).map
          eE₁.toMonoidHom =
        MulAction.stabilizer (ArithmeticFirstQuotient πE₂.toMonoidHom.ker) (N z).val := by
    ext δ
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact congrArg Subtype.val ((hN γ z).symm.trans (congrArg N (Subtype.ext hγ)))
    · intro hδ
      refine ⟨eE₁.symm δ, ?_, eE₁.apply_symm_apply δ⟩
      have hfix : eE₁.symm δ • z = z := by
        apply N.injective
        have haction := hN (eE₁.symm δ) z
        have hreturn := congrArg
          (fun γ : ArithmeticFirstQuotient πE₂.toMonoidHom.ker => γ • N z)
          (eE₁.apply_symm_apply δ)
        exact haction.trans (hreturn.trans (Subtype.ext hδ))
      exact congrArg Subtype.val hfix
  have hNF : N = F := (Classical.choose_spec nativeReconstruction).2 N ⟨hNstab, hN⟩
  have hFN (z : FirstCoverClosedPoint jE₁ Ω₁ πE₁) : F z = N z :=
    congrArg (fun T : FirstCoverClosedPoint (U := W₁.left) jE₁ Ω₁ πE₁ ≃
      FirstCoverClosedPoint (U := W₂.left) jE₂ Ω₂ πE₂ => T z) hNF.symm
  refine ⟨hfirst, hFmap, ?_, ?_⟩
  · intro γ z
    exact (hFN (γ • z)).trans ((hN γ z).trans
      (congrArg (fun t => eE₁ γ • t) (hFN z).symm))
  · intro x
    rw [hFN]
    change eX₂ (f (eX₁.symm (eX₁ x))) = eX₂ (f x)
    rw [eX₁.symm_apply_apply]

end AnabelianGeometry.FiniteField
