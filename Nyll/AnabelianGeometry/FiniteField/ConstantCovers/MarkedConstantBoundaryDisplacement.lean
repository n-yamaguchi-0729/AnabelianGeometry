/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.CanonicalMarkedConstantCover
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionRestrictionTransport
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverBoundaryInertia
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverAbelianizedInertia
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedBoundaryInertiaDirections
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricFrobeniusCosetPresentation
public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.ProCGroups.Abelian.AbelianizedGeometricPreimage
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.ArithmeticRestriction
public import Nyll.ProCGroups.Abelian.ConjugationDifferenceIntersection
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.FieldTheory.KrullTopology
public import Batteries.Logic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-!
# Native cusp displacement comparison at one actual constant degree

Restrict the original marked mixed map to an actual finite constant
extension. The induced first map retains its original inclusion square.
The intrinsic geometric Frobenius cosets match the full abelianized inertia
directions on these actual covers. Their inverse images in the geometric
kernels are therefore matched by that same first map.

Returning through the two original covering inclusions gives the original
full inertia plus the displacement of the specified Frobenius lift to the
exact constant degree. A target boundary point is returned to an original
rational boundary index using the actual point equivalence. No coherence
of independently selected cusp matches or inertia comparisons is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v

/-- The induced marked first map sends the full geometric kernel onto the other one. -/
private theorem firstEquivOfMarked_geometricKernel_map
    {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [T2Space P] [CompactSpace P]
    [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
    [T2Space P'] [CompactSpace P']
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
    [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
    (e : ArithmeticQuotient sigma π.toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma π'.toMonoidHom.ker)
    (he : ∀ x, arithmeticProjection sigma π' (e x) = arithmeticProjection sigma π x) :
    (arithmeticFirstProjection π).toMonoidHom.ker.map
        (firstEquivOfMarked sigma π π' e he).toMonoidHom =
      (arithmeticFirstProjection π').toMonoidHom.ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (firstEquivOfMarked_over_base sigma π π' e he x).trans hx
  · intro hy
    obtain ⟨x, rfl⟩ := (firstEquivOfMarked sigma π π' e he).surjective y
    exact ⟨x, (firstEquivOfMarked_over_base sigma π π' e he x).symm.trans hy, rfl⟩

/-- Compactness of the geometric subgroup makes its full first quotient totally disconnected. -/
private theorem firstQuotient_totallyDisconnected_of_compactKernel
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (D : Subgroup P) [D.Normal] [CompactSpace D] :
    TotallyDisconnectedSpace (ArithmeticFirstQuotient D) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (arithmeticFirstKernel D) (arithmeticFirstKernel_isClosed D)

/-- A square on actual arithmetic preimages gives the ambient inclusion square. -/
private theorem arithmeticPreimageSquare_coe
    {X : Type*} {Y : Type*} {P : Type*} {Q : Type*} {Γ : Type*}
    [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    [Group Γ] [TopologicalSpace Γ]
    {π : P →ₜ* Γ} {π' : Q →ₜ* Γ}
    (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) (G : OpenSubgroup Γ)
    (φ : X ≃ₜ* arithmeticPreimage π G) (ψ : Y ≃ₜ* arithmeticPreimage π' G)
    (t : X ≃ₜ* Y)
    (h : ∀ x, ψ (t x) = arithmeticPreimageEquiv e he G (φ x)) :
    ∀ x, ((arithmeticPreimage π' G).toSubgroup.subtype.comp ψ.toMonoidHom) (t x) =
      e (((arithmeticPreimage π G).toSubgroup.subtype.comp φ.toMonoidHom) x) := by
  intro x
  exact (congrArg (Subtype.val : arithmeticPreimage π' G → Q) (h x)).trans
    (arithmeticPreimageEquiv_coe e he G (φ x))

attribute [local instance] AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible

section InertiaMatch

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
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
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) x)

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he

include hpSigma hpq in
/-- The proved marked cusp match also gives its actual inertia direction. -/
private theorem exists_rationalBoundary_abelianInertia_image_of_markedSigma
    (P : RationalBoundaryPointOfOpen k c₁ j₁) :
    ∃ Q : RationalBoundaryPointOfOpen k c₂ j₂,
      (rationalFirstCoverAbelianInertia k κ Ω₁ c₁ j₁ P.val).map
          (TopologicalAbelianization.congr e₁).toMonoidHom =
        rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ Q.val := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨Q, hQ, -⟩ := exists_unique_rationalBoundary_coset_image_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he P
  exact ⟨Q, hQ.2⟩

end InertiaMatch

private theorem map_of_subgroup_square
    {P Q U V : Type*} [Group P] [Group Q] [Group U] [Group V]
    {A : Subgroup P} {B : Subgroup Q} {S : Subgroup U} {T : Subgroup V}
    {i : P →* U} {j : Q →* V} {e : P →* Q} (f : U →* V)
    (h : A.map e = B) (hs : A.map i = S) (ht : B.map j = T)
    (comm : ∀ x, j (e x) = f (i x)) : S.map f = T := by
  have hc : f.comp i = j.comp e := MonoidHom.ext fun x => (comm x).symm
  rw [← hs, ← ht, ← h, Subgroup.map_map, Subgroup.map_map, hc]

/-- A finite étale cover of an affine scheme has affine source. -/
theorem affine_cover_source {X : Scheme.{u}} [IsAffine X] (W : AlgebraicGeometry.FiniteEtale X) :
    IsAffine W.left := by
  have : IsAffineHom (show W.left ⟶ X from W.hom) :=
    (show IsFiniteEtale W.hom from W.prop).toIsFinite.toIsAffineHom
  exact isAffine_of_isAffineHom (X := W.left) (Y := X) W.hom

/-- The structural map of the original constant cover retains geometric connectedness. -/
theorem connected_constant_cover_fst (K L : Type u) [Field K] [Field L] [Algebra K L]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap K L)))]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [GeometricallyConnected f] :
    GeometricallyConnected (Limits.pullback.fst (originalConstantFieldCover K L).hom f) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from @GeometricallyConnected))
    (IsPullback.of_hasPullback (originalConstantFieldCover K L).hom f).flip
    (inferInstance : GeometricallyConnected f)

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Fintype k] [Field κ] [Field Ω₁] [Field Ω₂]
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
  (he : ∀ x, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e x) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) x)

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "A₁" =>
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₁)))
local notation "A₂" =>
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₂)))


variable (E : IntermediateField k κ) [FiniteDimensional k E]
  [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (a : G ≃ₜ* Gal(κ/E))
  (ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x)

include hpSigma hpq hfix ha in
/-- At the actual degree of each finite constant extension, the same
original first map matches an original cusp inertia plus its full geometric
Frobenius displacement with a target cusp inertia plus the corresponding
displacement. The target index and every finite-cover comparison are
constructed from the original marked mixed map. -/
theorem exists_rationalBoundary_displacement_map_at_degree
    (hAll₂ : ∀ x : C₂, IsClosed ({x} : Set C₂) → x ∉ Set.range j₂ →
      ∃ Q : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of k))) c₂,
        Q.val (IsLocalRing.closedPoint k) = x)
    (P : RationalBoundaryPointOfOpen k c₁ j₁)
    (d : ArithmeticFirstQuotient (π₁).toMonoidHom.ker)
    (hd : arithmeticFirstProjection π₁ d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ) :
    ∃ Q : RationalBoundaryPointOfOpen k c₂ j₂,
      (rationalFirstCoverInertia k κ Ω₁ c₁ j₁ P.val ⊔
          conjugationDifferenceImage A₁ (d ^ Module.finrank k E)).map (e₁).toMonoidHom =
        rationalFirstCoverInertia k κ Ω₂ c₂ j₂ Q.val ⊔
          conjugationDifferenceImage A₂ ((e₁ d) ^ Module.finrank k E) := by
  have : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  have : Smooth c₁ := SmoothOfRelativeDimension.smooth 1 c₁
  have : Smooth c₂ := SmoothOfRelativeDimension.smooth 1 c₂
  have : IsLocallyNoetherian C₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
  have : IsLocallyNoetherian C₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
  have : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
  have : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
  have : CharP E q := charP_of_injective_algebraMap (algebraMap k E).injective q
  let W₁ := (pullback (j₁ ≫ c₁)).obj (originalConstantFieldCover k E)
  let W₂ := (pullback (j₂ ≫ c₂)).obj (originalConstantFieldCover k E)
  let cE₁ := constantBaseChangeCompactificationStructure k E c₁
  let cE₂ := constantBaseChangeCompactificationStructure k E c₂
  let jE₁ := constantBaseChangeOpen k E c₁ j₁
  let jE₂ := constantBaseChangeOpen k E c₂ j₂
  let fE₁ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₁ ≫ c₁)
  let fE₂ := Limits.pullback.fst (originalConstantFieldCover k E).hom (j₂ ≫ c₂)
  have : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
  have : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
  have : IsNormalIntegral W₁.left := isNormalIntegral_left_of_isConnected_finiteEtale W₁
  have : IsNormalIntegral W₂.left := isNormalIntegral_left_of_isConnected_finiteEtale W₂
  have : IsLocallyNoetherian W₁.left := isLocallyNoetherian_left_finiteEtale W₁
  have : IsLocallyNoetherian W₂.left := isLocallyNoetherian_left_finiteEtale W₂
  have : IsAffine W₁.left := affine_cover_source W₁
  have : IsAffine W₂.left := affine_cover_source W₂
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
  have hconnected₁ : GeometricallyConnected fE₁ := connected_constant_cover_fst k E (j₁ ≫ c₁)
  have hconnected₂ : GeometricallyConnected fE₂ := connected_constant_cover_fst k E (j₂ ≫ c₂)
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
  have constantGaloisT1 : T1Space Gal(κ/E) := by
    have : Algebra.IsSeparable E κ := (inferInstance : IsSepClosure E κ).separable
    have : Algebra.IsIntegral E κ := ⟨Algebra.IsSeparable.isIntegral E⟩
    have : T2Space Gal(κ/E) := krullTopology_t2 (K := E) (L := κ)
    exact T2Space.t1Space
  let πE₁ := arithmeticFundamentalGroupHom E κ fE₁ (W₁.left.genericExtensionMorphism Ω₁)
  let πE₂ := arithmeticFundamentalGroupHom E κ fE₂ (W₂.left.genericExtensionMorphism Ω₂)
  have firstNativeKernelCompact : CompactSpace πE₁.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₁
  have secondNativeKernelCompact : CompactSpace πE₂.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker πE₂
  let PE₁ := ArithmeticFirstQuotient πE₁.toMonoidHom.ker
  let PE₂ := ArithmeticFirstQuotient πE₂.toMonoidHom.ker
  let actionE₁ := firstCoverNormalizationPointAction (U := W₁.left) jE₁ Ω₁ πE₁
  let actionE₂ := firstCoverNormalizationPointAction (U := W₂.left) jE₂ Ω₂ πE₂
  have : TotallyDisconnectedSpace PE₁ :=
    firstQuotient_totallyDisconnected_of_compactKernel πE₁.toMonoidHom.ker
  have : TotallyDisconnectedSpace PE₂ :=
    firstQuotient_totallyDisconnected_of_compactKernel πE₂.toMonoidHom.ker
  let AE₁ := (arithmeticFirstProjection πE₁).toMonoidHom.ker
  let AE₂ := (arithmeticFirstProjection πE₂).toMonoidHom.ker
  let φ₁ := constantCoverGenericFirstQuotientEquiv k κ Ω₁ (j₁ ≫ c₁) E G hfix a ha
  let φ₂ := constantCoverGenericFirstQuotientEquiv k κ Ω₂ (j₂ ≫ c₂) E G hfix a ha
  let ι₁ := (arithmeticPreimage (arithmeticFirstProjection π₁) G).toSubgroup.subtype.comp
    φ₁.toMonoidHom
  let ι₂ := (arithmeticPreimage (arithmeticFirstProjection π₂) G).toSubgroup.subtype.comp
    φ₂.toMonoidHom
  obtain ⟨eE, heE, hfirst⟩ := exists_constantCoverGenericMarkedEquiv_first
    k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) E G hfix a ha sigma e he
  let eE₁ := firstEquivOfMarked sigma πE₁ πE₂ eE heE
  have hfirstCoe := arithmeticPreimageSquare_coe
    (X := PE₁) (Y := PE₂)
    (π := arithmeticFirstProjection π₁) (π' := arithmeticFirstProjection π₂)
    e₁ (firstEquivOfMarked_over_base sigma π₁ π₂ e he) G φ₁ φ₂ eE₁ hfirst
  obtain ⟨P_E, hIP⟩ := exists_constantCover_boundaryPoint_inertia_map
    k κ Ω₁ c₁ j₁ E G hfix a ha P
  let matchAt (q₁ : W₁.left ⟶ Spec (.of E)) (q₂ : W₂.left ⟶ Spec (.of E)) : Prop := by
    let πq₁ := arithmeticFundamentalGroupHom E κ q₁ (W₁.left.genericExtensionMorphism Ω₁)
    let πq₂ := arithmeticFundamentalGroupHom E κ q₂ (W₂.left.genericExtensionMorphism Ω₂)
    let Pq₁ := ArithmeticFirstQuotient πq₁.toMonoidHom.ker
    let Pq₂ := ArithmeticFirstQuotient πq₂.toMonoidHom.ker
    let action₁ := firstCoverNormalizationPointAction (U := W₁.left) jE₁ Ω₁ πq₁
    let action₂ := firstCoverNormalizationPointAction (U := W₂.left) jE₂ Ω₂ πq₂
    let I₁ (R : RationalBoundaryPointOfOpen E cE₁ jE₁) : Subgroup Pq₁ :=
      (@MulAction.stabilizer Pq₁
        (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πq₁) inferInstance action₁
        (firstCoverNormalizationPointMk (U := W₁.left) jE₁ Ω₁ πq₁
          (rationalNormalizationLift E Ω₁ cE₁ jE₁ R.val))) ⊓
        (arithmeticFirstProjection πq₁).toMonoidHom.ker
    let I₂ (R : RationalBoundaryPointOfOpen E cE₂ jE₂) : Subgroup Pq₂ :=
      (@MulAction.stabilizer Pq₂
        (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πq₂) inferInstance action₂
        (firstCoverNormalizationPointMk (U := W₂.left) jE₂ Ω₂ πq₂
          (rationalNormalizationLift E Ω₂ cE₂ jE₂ R.val))) ⊓
        (arithmeticFirstProjection πq₂).toMonoidHom.ker
    have firstKernelCompact : CompactSpace πq₁.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πq₁
    have secondKernelCompact : CompactSpace πq₂.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker πq₂
    let markedMaps : Type _ :=
      ArithmeticQuotient sigma πq₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma πq₂.toMonoidHom.ker
    let overBase (e' : markedMaps) : Prop :=
      ∀ x, arithmeticProjection sigma πq₂ (e' x) = arithmeticProjection sigma πq₁ x
    let firstMaps (e' : markedMaps) (he' : overBase e') : Pq₁ ≃ₜ* Pq₂ :=
      firstEquivOfMarked sigma πq₁ πq₂ e' he'
    let abelianMaps (e' : markedMaps) (he' : overBase e') :
        TopologicalAbelianization Pq₁ ≃ₜ* TopologicalAbelianization Pq₂ :=
      TopologicalAbelianization.congr (firstMaps e' he')
    let abelianI₁ (R : RationalBoundaryPointOfOpen E cE₁ jE₁) :
        Subgroup (TopologicalAbelianization Pq₁) :=
      (I₁ R).map (TopologicalAbelianization.mk Pq₁)
    let abelianI₂ (T : RationalBoundaryPointOfOpen E cE₂ jE₂) :
        Subgroup (TopologicalAbelianization Pq₂) :=
      (I₂ T).map (TopologicalAbelianization.mk Pq₂)
    exact
      ∀ (e' : markedMaps) (he' : overBase e')
        (R : RationalBoundaryPointOfOpen E cE₁ jE₁),
        ∃ T : RationalBoundaryPointOfOpen E cE₂ jE₂,
          (abelianI₁ R).map (abelianMaps e' he').toMonoidHom = abelianI₂ T
  have htyped : matchAt (jE₁ ≫ cE₁) (jE₂ ≫ cE₂) := fun e' he' R =>
    exists_rationalBoundary_abelianInertia_image_of_markedSigma
      E κ Ω₁ Ω₂ cE₁ cE₂ jE₁ jE₂ sigma p hpSigma q hpq e' he' R
  have hactual : matchAt fE₁ fE₂ := (congrArg₂ matchAt hbase₁ hbase₂).mp htyped
  obtain ⟨Q_E, hdir⟩ := hactual eE heE P_E
  obtain ⟨Q, hIQ⟩ := exists_original_boundaryPoint_inertia_map
    k κ Ω₂ c₂ j₂ E G hfix a ha hAll₂ Q_E
  let IE₁ : Subgroup PE₁ :=
    (@MulAction.stabilizer PE₁
      (FirstCoverNormalizationPoint (U := W₁.left) jE₁ Ω₁ πE₁) inferInstance actionE₁
      (firstCoverNormalizationPointMk (U := W₁.left) jE₁ Ω₁ πE₁
        (rationalNormalizationLift E Ω₁ cE₁ jE₁ P_E.val))) ⊓ AE₁
  let IE₂ : Subgroup PE₂ :=
    (@MulAction.stabilizer PE₂
      (FirstCoverNormalizationPoint (U := W₂.left) jE₂ Ω₂ πE₂) inferInstance actionE₂
      (firstCoverNormalizationPointMk (U := W₂.left) jE₂ Ω₂ πE₂
        (rationalNormalizationLift E Ω₂ cE₂ jE₂ Q_E.val))) ⊓ AE₂
  change IE₁.map ι₁ = rationalFirstCoverInertia k κ Ω₁ c₁ j₁ P.val at hIP
  change IE₂.map ι₂ = rationalFirstCoverInertia k κ Ω₂ c₂ j₂ Q.val at hIQ
  change (IE₁.map (TopologicalAbelianization.mk PE₁)).map
      (TopologicalAbelianization.congr eE₁).toMonoidHom =
    IE₂.map (TopologicalAbelianization.mk PE₂) at hdir
  have hAE : AE₁.map eE₁.toMonoidHom = AE₂ :=
    firstEquivOfMarked_geometricKernel_map sigma πE₁ πE₂ eE heE
  have hpre := abelianizedGeometricPreimage_map_of_image_eq AE₁ IE₁ AE₂ IE₂ eE₁ hAE hdir
  have hA₁ : AE₁.map ι₁ = A₁ :=
    constantCoverFirst_geometricKernel_map k κ Ω₁ c₁ j₁ E G hfix a ha
  have hA₂ : AE₂.map ι₂ = A₂ :=
    constantCoverFirst_geometricKernel_map k κ Ω₂ c₂ j₂ E G hfix a ha
  obtain ⟨δ, hδ, hιδ⟩ := exists_constantCoverFirst_frobenius_lift_power
    k κ Ω₁ c₁ j₁ E G hfix a ha d hd
  have hδ₂ : arithmeticFirstProjection πE₂ (eE₁ δ) =
      FiniteField.frobeniusAlgEquivOfAlgebraic E κ :=
    (firstEquivOfMarked_over_base sigma πE₁ πE₂ eE heE δ).trans hδ
  have hιδ₂ : ι₂ (eE₁ δ) = (e₁ d) ^ Module.finrank k E :=
    (hfirstCoe δ).trans ((congrArg e₁ hιδ).trans (map_pow e₁ d (Module.finrank k E)))
  have hpre₁Raw := finiteField_map_abelianizedGeometricPreimage_eq
    E κ (arithmeticFirstProjection πE₁) A₁ ι₁ hA₁ δ hδ IE₁ inf_le_right
  have hpre₂Raw := finiteField_map_abelianizedGeometricPreimage_eq
    E κ (arithmeticFirstProjection πE₂) A₂ ι₂ hA₂ (eE₁ δ) hδ₂ IE₂ inf_le_right
  have hpre₁ := hpre₁Raw.trans
    (congrArg₂ (fun I x => I ⊔ conjugationDifferenceImage A₁ x) hIP hιδ)
  have hpre₂ := hpre₂Raw.trans
    (congrArg₂ (fun I x => I ⊔ conjugationDifferenceImage A₂ x) hIQ hιδ₂)
  exact ⟨Q, map_of_subgroup_square (e₁).toMonoidHom hpre hpre₁ hpre₂ hfirstCoe⟩

end AnabelianGeometry.FiniteField.ArithmeticSection
