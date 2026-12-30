/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedClosedPointReconstruction
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPointOrbits
public import Nyll.ProCGroups.FiniteGroups.Actions.EquivariantOrbitDescent
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The original closed base points recovered from the same mixed map

The actual first-cover base map is surjective, and its fibers are precisely
the full first-quotient orbits. The reconstructed equivariant equivalence
therefore descends to a unique equivalence of the original closed points.
It retains the original interior and boundary. Full inertia intersections
are transported by the same first map and its unchanged arithmetic label.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

section PointBase

variable {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
  (j : U ⟶ C) [IsOpenImmersion j]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)

/-- The actual closed center of an original closed first-cover point. -/
def firstCoverClosedPointBase (x : FirstCoverClosedPoint j Ω π) : closedPoints C :=
  ⟨firstCoverNormalizationBase j Ω π x.val, mem_closedPoints_iff.mpr x.property⟩

/-- The original normalization supplies a closed first-cover point over
every original closed base point, with its actual center unchanged. -/
theorem firstCoverClosedPointBase_surjective :
    Function.Surjective (firstCoverClosedPointBase j Ω π) := by
  intro x
  obtain ⟨z, hz⟩ := firstCoverNormalizationBase_surjective j Ω π x.val
  have hclosed : IsClosed ({firstCoverNormalizationBase j Ω π z} : Set C) := by
    rw [hz]
    exact mem_closedPoints_iff.mp x.property
  exact ⟨⟨z, hclosed⟩, Subtype.ext hz⟩

omit [IsIntegral C] in
/-- The actual first action keeps the original closed center. -/
theorem firstCoverClosedPointBase_smul
    (g : ArithmeticFirstQuotient π.toMonoidHom.ker) (x : FirstCoverClosedPoint j Ω π) :
    firstCoverClosedPointBase j Ω π (g • x) = firstCoverClosedPointBase j Ω π x :=
  Subtype.ext (firstCoverNormalizationBase_smul j Ω π g x.val)

/-- Two original closed first-cover points have the same center exactly
when they lie in one orbit of the original full first quotient. -/
theorem firstCoverClosedPointBase_eq_iff [IsNormalIntegral C]
    (x y : FirstCoverClosedPoint j Ω π) :
    firstCoverClosedPointBase j Ω π x = firstCoverClosedPointBase j Ω π y ↔
      ∃ g : ArithmeticFirstQuotient π.toMonoidHom.ker, g • x = y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := firstCoverNormalizationPoint_exists_smul_of_base_eq j Ω π
      x.val y.val (congrArg Subtype.val h)
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact (firstCoverClosedPointBase_smul j Ω π g x).symm

end PointBase

variable (k κ Ω₁ Ω₂ : Type u) [Field k] [Finite k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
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
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))
local notation "X₁" => FirstCoverClosedPoint j₁ Ω₁ π₁
local notation "X₂" => FirstCoverClosedPoint j₂ Ω₂ π₂
local notation "b₁" => firstCoverClosedPointBase j₁ Ω₁ π₁
local notation "b₂" => firstCoverClosedPointBase j₂ Ω₂ π₂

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
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "e₁" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "F" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same marked mixed map determines the unique actual closed-base
equivalence through the original first-cover centers. -/
theorem exists_unique_closedBaseEquiv_of_markedSigma :
    ∃! f : closedPoints C₁ ≃ closedPoints C₂, ∀ x : X₁, f (b₁ x) = b₂ (F x) := by
  exact ProCGroups.exists_unique_equiv_of_equivariant_fibers (e₁).toMulEquiv F b₁ b₂
    (firstCoverClosedPointBase_surjective j₁ Ω₁ π₁)
    (firstCoverClosedPointBase_surjective j₂ Ω₂ π₂)
    (firstCoverClosedPointBase_smul j₁ Ω₁ π₁)
    (firstCoverClosedPointBase_smul j₂ Ω₂ π₂)
    (fun x y h => (firstCoverClosedPointBase_eq_iff j₁ Ω₁ π₁ x y).mp h)
    (fun x y h => (firstCoverClosedPointBase_eq_iff j₂ Ω₂ π₂ x y).mp h)
    (firstCoverClosedPointMapOfMarkedSigma_smul
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original compactification's closed-point correspondence, obtained
by descent of the unique actual first-cover correspondence. -/
def closedBaseEquivOfMarkedSigma : closedPoints C₁ ≃ closedPoints C₂ :=
  Classical.choose (exists_unique_closedBaseEquiv_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂)

local notation "f" => closedBaseEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The descended equivalence retains the center of every original lift,
so it is independent of every choice made in lifting a base point. -/
theorem closedBaseEquivOfMarkedSigma_base (x : X₁) : f (b₁ x) = b₂ (F x) :=
  (Classical.choose_spec (exists_unique_closedBaseEquiv_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂)).1 x

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Every actual closed boundary point is carried to an actual closed
boundary point, and every interior point remains interior. -/
theorem closedBaseEquivOfMarkedSigma_boundary (x : closedPoints C₁) :
    x.val ∉ Set.range j₁ ↔ (f x).val ∉ Set.range j₂ := by
  obtain ⟨z, rfl⟩ := firstCoverClosedPointBase_surjective j₁ Ω₁ π₁ x
  rw [closedBaseEquivOfMarkedSigma_base]
  exact not_congr (firstCoverClosedPointMapOfMarkedSigma_interior_iff
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ z).symm

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same original first map preserves the full geometric intersection
of each decomposition group, including its wild part. -/
theorem firstCoverClosedPointMapOfMarkedSigma_inertia (x : X₁) :
    ((MulAction.stabilizer P₁ x.val) ⊓
        (arithmeticFirstProjection π₁).toMonoidHom.ker).map (e₁).toMonoidHom =
      (MulAction.stabilizer P₂ (F x).val) ⊓
        (arithmeticFirstProjection π₂).toMonoidHom.ker := by
  have hD :
      (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom =
        MulAction.stabilizer P₂ (F x).val :=
    firstCoverClosedPointMapOfMarkedSigma_decomposition
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  have hDmem (y : P₂) :
      (y ∈ (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom) =
        (y ∈ MulAction.stabilizer P₂ (F x).val) :=
    congrArg (fun D : Subgroup P₂ => y ∈ D) hD
  have hπ := firstEquivOfMarked_over_base sigma π₁ π₂ e he
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨a, ⟨haD, haA⟩, rfl⟩
    refine ⟨?_, (hπ a).trans haA⟩
    exact (hDmem (e₁ a)).mp ⟨a, haD, rfl⟩
  · rintro ⟨hgD, hgA⟩
    obtain ⟨a, haD, hag⟩ := (hDmem g).mpr hgD
    refine ⟨a, ⟨haD, ?_⟩, hag⟩
    exact (hπ a).symm.trans ((congrArg (arithmeticFirstProjection π₂) hag).trans hgA)

end AnabelianGeometry.FiniteField
