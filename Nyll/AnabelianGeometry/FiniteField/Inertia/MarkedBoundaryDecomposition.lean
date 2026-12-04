/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedRationalBoundaryDecomposition
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedConstantCoverDecompositionDescent
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalMarkedConstantCover
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverBoundaryRationality
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverInteriorSections
public import Nyll.GaloisCohomology.Topology.OpenConstantField
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.SchemeTheory.Pi1.FiniteEtale.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The original marked map preserves every closed boundary decomposition group

Intersecting the two original open constant subgroups supplies one actual
finite constant field which rationalizes both entire boundaries. The native
marked comparison on those constant covers retains the original first map.
Rational boundary reconstruction on that cover gives an actual target point,
and the original point equivalence returns its closedness and boundary
incidence to the original curve. The proved decomposition descent then
recovers equality of the original full decomposition groups.

The theorem makes no rationality assumption on either original boundary
and retains all closed residue degrees and every affine hyperbolic type.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

private local instance connectedLeftIntegral
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
    (W : FiniteEtale U) [IsConnected W] : IsIntegral W.left :=
  isIntegral_left_of_isConnected_finiteEtale W

private local instance geometricallyIntegralConnected
    {K : Type u} [Field K] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of K)) [GeometricallyIntegral c] : GeometricallyConnected c := by
  constructor
  intro L instL v Z fst snd h
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral v fst snd h
  infer_instance

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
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

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same marked mixed isomorphism carries the decomposition group of
every original closed boundary first-cover point onto that of an actual
original closed boundary point. No rational boundary or finite-constant
comparison data is an input. -/
theorem exists_firstCoverBoundaryPoint_of_markedSigma
    (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁)
    (hxclosed : IsClosed ({firstCoverNormalizationBase j₁ Ω₁ π₁ x} : Set C₁))
    (hxboundary : firstCoverNormalizationBase j₁ Ω₁ π₁ x ∉ Set.range j₁) :
    ∃ y : FirstCoverNormalizationPoint j₂ Ω₂ π₂,
      IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ y} : Set C₂) ∧
        firstCoverNormalizationBase j₂ Ω₂ π₂ y ∉ Set.range j₂ ∧
        (MulAction.stabilizer (ArithmeticFirstQuotient (π₁).toMonoidHom.ker) x).map
            (e₁).toMonoidHom =
          MulAction.stabilizer (ArithmeticFirstQuotient (π₂).toMonoidHom.ker) y := by
  classical
  let : Fintype k := Fintype.ofFinite k
  have : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  have : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  have : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  have : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  obtain ⟨H₁, hH₁⟩ := exists_openConstantSubgroup_boundaryRational k κ Ω₁ c₁ j₁
  obtain ⟨H₂, hH₂⟩ := exists_openConstantSubgroup_boundaryRational k κ Ω₂ c₂ j₂
  let G := H₁ ⊓ H₂
  obtain ⟨E, hfin, hfix, a, ha⟩ :=
    KummerTheory.exists_finiteIntermediateField_openSubgroup_equiv_apply G
  have : FiniteDimensional k E := hfin
  have : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  have : CharP E q := charP_of_injective_algebraMap (algebraMap k E).injective q
  have hE₁ : E.fixingSubgroup ≤ H₁.toSubgroup := by
    rw [hfix]
    exact inf_le_left
  have hE₂ : E.fixingSubgroup ≤ H₂.toSubgroup := by
    rw [hfix]
    exact inf_le_right
  let W₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
  let W₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let fE₁ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₁ ≫ c₁)
  let fE₂ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₂ ≫ c₂)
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
  let : Algebra U₁.functionField W₁.left.functionField := finiteEtaleFunctionFieldAlgebra W₁
  let : Algebra U₂.functionField W₂.left.functionField := finiteEtaleFunctionFieldAlgebra W₂
  let : Algebra W₁.left.functionField Ω₁ :=
    constantCoverGenericFieldAlgebra k κ Ω₁ (j₁ ≫ c₁) E
  let : Algebra W₂.left.functionField Ω₂ :=
    constantCoverGenericFieldAlgebra k κ Ω₂ (j₂ ≫ c₂) E
  have : IsScalarTower U₁.functionField W₁.left.functionField Ω₁ :=
    constantCover_genericField_isScalarTower k κ Ω₁ (j₁ ≫ c₁) E
  have : IsScalarTower U₂.functionField W₂.left.functionField Ω₂ :=
    constantCover_genericField_isScalarTower k κ Ω₂ (j₂ ≫ c₂) E
  have : IsSepClosure W₁.left.functionField Ω₁ :=
    constantCover_isSepClosure k κ Ω₁ (j₁ ≫ c₁) E
  have : IsSepClosure W₂.left.functionField Ω₂ :=
    constantCover_isSepClosure k κ Ω₂ (j₂ ≫ c₂) E
  let πE₁ := arithmeticFundamentalGroupHom E κ fE₁ (W₁.left.genericExtensionMorphism Ω₁)
  let πE₂ := arithmeticFundamentalGroupHom E κ fE₂ (W₂.left.genericExtensionMorphism Ω₂)
  have constantGaloisT1 : T1Space Gal(κ/E) := by
    have : Algebra.IsSeparable E κ := (inferInstance : IsSepClosure E κ).separable
    have : Algebra.IsIntegral E κ := ⟨Algebra.IsSeparable.isIntegral E⟩
    have : T2Space Gal(κ/E) := krullTopology_t2 (K := E) (L := κ)
    exact T2Space.t1Space
  have firstNativeKernelCompact : CompactSpace πE₁.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₁
  have secondNativeKernelCompact : CompactSpace πE₂.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₂
  let eX₁ := constantCoverFirstNormalizationPointEquiv k κ Ω₁ c₁ j₁ E G hfix a ha
  let eX₂ := constantCoverFirstNormalizationPointEquiv k κ Ω₂ c₂ j₂ E G hfix a ha
  let xE := eX₁ x
  have hxEclosed : IsClosed ({firstCoverNormalizationBase jE₁ Ω₁ πE₁ xE} :
      Set (constantBaseChangeCompactification k E c₁)) :=
    (constantCoverFirstNormalizationPointEquiv_closed_iff
      k κ Ω₁ c₁ j₁ E G hfix a ha x).mp hxclosed
  have hxEboundary : firstCoverNormalizationBase jE₁ Ω₁ πE₁ xE ∉ Set.range jE₁ := by
    intro h
    exact hxboundary ((constantCoverFirstNormalizationPointEquiv_interior_iff
      k κ Ω₁ c₁ j₁ E G hfix a ha x).mpr h)
  have hAll₁ : ∀ z : constantBaseChangeCompactification k E c₁,
      IsClosed ({z} : Set (constantBaseChangeCompactification k E c₁)) →
      z ∉ Set.range jE₁ → ∃ P : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of E))) cE₁,
        P.val (IsLocalRing.closedPoint E) = z := by
    intro z _ hz
    exact hH₁ E hfin hE₁ z hz
  have hAll₂ : ∀ z : constantBaseChangeCompactification k E c₂,
      IsClosed ({z} : Set (constantBaseChangeCompactification k E c₂)) →
      z ∉ Set.range jE₂ → ∃ P : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of E))) cE₂,
        P.val (IsLocalRing.closedPoint E) = z := by
    intro z _ hz
    exact hH₂ E hfin hE₂ z hz
  obtain ⟨eE, heE, hfirst⟩ := exists_constantCoverGenericMarkedEquiv_first
    k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) E G hfix a ha sigma e he
  let eE₁ := firstEquivOfMarked sigma πE₁ πE₂ eE heE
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
    ∀ (e' : ArithmeticQuotient sigma πq₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πq₂.toMonoidHom.ker)
      (he' : ∀ z, arithmeticProjection sigma πq₂ (e' z) =
        arithmeticProjection sigma πq₁ z),
      (∀ z : constantBaseChangeCompactification k E c₁,
        IsClosed ({z} : Set (constantBaseChangeCompactification k E c₁)) →
        z ∉ Set.range jE₁ → ∃ P : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of E))) cE₁,
          P.val (IsLocalRing.closedPoint E) = z) →
      (∀ z : constantBaseChangeCompactification k E c₂,
        IsClosed ({z} : Set (constantBaseChangeCompactification k E c₂)) →
        z ∉ Set.range jE₂ → ∃ Q : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of E))) cE₂,
          Q.val (IsLocalRing.closedPoint E) = z) →
      ∀ z : FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πq₁,
        IsClosed ({firstCoverNormalizationBase jE₁ Ω₁ πq₁ z} :
          Set (constantBaseChangeCompactification k E c₁)) →
        firstCoverNormalizationBase jE₁ Ω₁ πq₁ z ∉ Set.range jE₁ →
        ∃ w : FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πq₂,
          IsClosed ({firstCoverNormalizationBase jE₂ Ω₂ πq₂ w} :
            Set (constantBaseChangeCompactification k E c₂)) ∧
          firstCoverNormalizationBase jE₂ Ω₂ πq₂ w ∉ Set.range jE₂ ∧
          (MulAction.stabilizer Pq₁ z).map
              (firstEquivOfMarked sigma πq₁ πq₂ e' he').toMonoidHom =
            MulAction.stabilizer Pq₂ w
  have htyped : nativeAt (jE₁ ≫ cE₁) (jE₂ ≫ cE₂) := fun e' he' =>
    exists_firstCoverBoundaryPoint_of_markedSigma_of_rationalBoundaries
      E κ Ω₁ Ω₂ cE₁ cE₂ jE₁ jE₂ sigma p hpSigma q hpq e' he'
  have hnative : nativeAt fE₁ fE₂ := (congrArg₂ nativeAt hbase₁ hbase₂).mp htyped
  obtain ⟨yE, hyEclosed, hyEboundary, hDyE⟩ :=
    hnative eE heE hAll₁ hAll₂ xE hxEclosed hxEboundary
  let y := eX₂.symm yE
  have heY : eX₂ y = yE := eX₂.apply_symm_apply yE
  have hyclosed : IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ y} : Set C₂) := by
    apply (constantCoverFirstNormalizationPointEquiv_closed_iff
      k κ Ω₂ c₂ j₂ E G hfix a ha y).mpr
    change IsClosed ({firstCoverNormalizationBase jE₂ Ω₂ πE₂ (eX₂ y)} :
      Set (constantBaseChangeCompactification k E c₂))
    rw [heY]
    exact hyEclosed
  have hyboundary : firstCoverNormalizationBase j₂ Ω₂ π₂ y ∉ Set.range j₂ := by
    intro h
    have hE := (constantCoverFirstNormalizationPointEquiv_interior_iff
      k κ Ω₂ c₂ j₂ E G hfix a ha y).mp h
    change firstCoverNormalizationBase jE₂ Ω₂ πE₂ (eX₂ y) ∈ Set.range jE₂ at hE
    rw [heY] at hE
    exact hyEboundary hE
  let φ₁ := constantCoverGenericFirstQuotientEquiv k κ Ω₁ (j₁ ≫ c₁) E G hfix a ha
  let φ₂ := constantCoverGenericFirstQuotientEquiv k κ Ω₂ (j₂ ≫ c₂) E G hfix a ha
  let eR := φ₁.trans ((arithmeticPreimageEquiv e₁ he₁ G).trans φ₂.symm)
  have hmaps : eE₁.toMonoidHom = eR.toMonoidHom := by
    apply MonoidHom.ext
    intro δ
    apply φ₂.injective
    change φ₂ (eE₁ δ) = φ₂ (φ₂.symm (arithmeticPreimageEquiv e₁ he₁ G (φ₁ δ)))
    have hnativeFirst := hfirst δ
    have hreturn := φ₂.apply_symm_apply (arithmeticPreimageEquiv e₁ he₁ G (φ₁ δ))
    exact hnativeFirst.trans hreturn.symm
  let actionE₁ : MulAction (ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πE₁) :=
    firstCoverNormalizationPointAction (U := W₁.left) jE₁ Ω₁ πE₁
  let actionE₂ : MulAction (ArithmeticFirstQuotient πE₂.toMonoidHom.ker)
      (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πE₂) :=
    firstCoverNormalizationPointAction (U := W₂.left) jE₂ Ω₂ πE₂
  have hDE : (@MulAction.stabilizer (ArithmeticFirstQuotient πE₁.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πE₁)
        inferInstance actionE₁ xE).map eR.toMonoidHom =
      @MulAction.stabilizer (ArithmeticFirstQuotient πE₂.toMonoidHom.ker)
        (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πE₂)
        inferInstance actionE₂ (eX₂ y) := by
    rw [heY, ← hmaps]
    exact hDyE
  refine ⟨y, hyclosed, hyboundary, ?_⟩
  exact firstCover_decomposition_map_eq_of_constantCover
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ E G hfix a ha hhyperbolic₁ hhyperbolic₂
      e₁ he₁ x y hxclosed hyclosed hDE

end AnabelianGeometry.FiniteField
