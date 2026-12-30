/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedInteriorPointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedBoundaryDecomposition
public import Nyll.AnabelianGeometry.FiniteField.PointSections.FirstCoverSeparatedness
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.ConjugationDifferenceIntersection
public import Mathlib.Algebra.Group.Subgroup.Map
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Reconstruction of all original closed first-cover points

The original interior decomposition theorem and the boundary theorem apply
to the same first map induced by the given marked mixed isomorphism. Their
combination gives an actual target closed point for each original closed
point. Separatedness makes this target unique. Applying the same argument to
the inverse mixed map proves surjectivity, because its induced first map is
the inverse of the original one.

The resulting unique point equivalence preserves every literal full
decomposition subgroup and is equivariant for that same original first map.
It also preserves the distinction between interior and boundary points.
All closed residue degrees and all affine hyperbolic types are included.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

universe u v

section PointType

variable {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
  (j : U ⟶ C) [IsOpenImmersion j]
  (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
  [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ* Γ)

/-- All actual first-cover points with closed center on the original
compactification, including the original open and its entire boundary. -/
abbrev FirstCoverClosedPoint :=
  {x : FirstCoverNormalizationPoint j Ω π //
    IsClosed ({firstCoverNormalizationBase j Ω π x} : Set C)}

/-- The original action preserves the original center and hence all
closed points, without selecting an arithmetic residue embedding. -/
instance firstCoverClosedPointAction :
    MulAction (ArithmeticFirstQuotient π.toMonoidHom.ker) (FirstCoverClosedPoint j Ω π) where
  smul γ x := ⟨γ • x.val, by
    rw [firstCoverNormalizationBase_smul]
    exact x.property⟩
  one_smul x := Subtype.ext (one_smul _ _)
  mul_smul γ δ x := Subtype.ext (mul_smul γ δ x.val)

end PointType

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

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
private theorem exists_firstCoverClosedPoint_preserving_incidence (x : X₁) :
    ∃ y : X₂, (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom =
      MulAction.stabilizer P₂ y.val ∧
      (firstCoverNormalizationBase j₂ Ω₂ π₂ y.val ∈ Set.range j₂ ↔
        firstCoverNormalizationBase j₁ Ω₁ π₁ x.val ∈ Set.range j₁) := by
  classical
  by_cases hxin : firstCoverNormalizationBase j₁ Ω₁ π₁ x.val ∈ Set.range j₁
  · obtain ⟨y, hy, -⟩ := exists_unique_firstCoverInteriorPoint_of_markedSigma
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
        ⟨x.val, x.property, hxin⟩
    exact ⟨⟨y.val, y.property.1⟩, hy, ⟨fun _ => hxin, fun _ => y.property.2⟩⟩
  · obtain ⟨y, hy, hyout, hD⟩ := exists_firstCoverBoundaryPoint_of_markedSigma
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
        x.val x.property hxin
    exact ⟨⟨y, hy⟩, hD, ⟨fun h => False.elim (hyout h), fun h => False.elim (hxin h)⟩⟩

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same induced first map sends every actual closed decomposition
group to the decomposition group of a unique actual closed point. -/
theorem exists_unique_firstCoverClosedPoint_of_markedSigma (x : X₁) :
    ∃! y : X₂, (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom =
      MulAction.stabilizer P₂ y.val := by
  obtain ⟨y, hy, -⟩ := exists_firstCoverClosedPoint_preserving_incidence
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  refine ⟨y, hy, ?_⟩
  intro z hz
  exact Subtype.ext (firstCoverNormalizationPoint_eq_of_stabilizer_eq
    k κ Ω₂ c₂ j₂ hhyperbolic₂ z.val y.val z.property y.property (hz.symm.trans hy))

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual target selected by its unique original decomposition group. -/
def firstCoverClosedPointMapOfMarkedSigma (x : X₁) : X₂ :=
  Classical.choose (exists_unique_firstCoverClosedPoint_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x)

local notation "f" => firstCoverClosedPointMapOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Exact full decomposition preservation for the original induced map. -/
theorem firstCoverClosedPointMapOfMarkedSigma_decomposition (x : X₁) :
    (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom =
      MulAction.stabilizer P₂ (f x).val :=
  (Classical.choose_spec (exists_unique_firstCoverClosedPoint_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x)).1

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The reconstructed closed point is interior exactly when the original
point is interior. In particular the entire boundary is preserved. -/
theorem firstCoverClosedPointMapOfMarkedSigma_interior_iff (x : X₁) :
    firstCoverNormalizationBase j₂ Ω₂ π₂ (f x).val ∈ Set.range j₂ ↔
      firstCoverNormalizationBase j₁ Ω₁ π₁ x.val ∈ Set.range j₁ := by
  obtain ⟨y, hy, hinc⟩ := exists_firstCoverClosedPoint_preserving_incidence
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  have heq : (f x).val = y.val := firstCoverNormalizationPoint_eq_of_stabilizer_eq
    k κ Ω₂ c₂ j₂ hhyperbolic₂ (f x).val y.val (f x).property y.property
      ((firstCoverClosedPointMapOfMarkedSigma_decomposition
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x).symm.trans hy)
  rw [heq]
  exact hinc

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Reversing the same original mixed map supplies surjectivity; S10
supplies injectivity. No independent point correspondence is assumed. -/
theorem firstCoverClosedPointMapOfMarkedSigma_bijective : Function.Bijective f := by
  have hmap := firstCoverClosedPointMapOfMarkedSigma_decomposition
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply firstCoverNormalizationPoint_eq_of_stabilizer_eq
      k κ Ω₁ c₁ j₁ hhyperbolic₁ x.val y.val x.property y.property
    apply (e₁).toMulEquiv.mapSubgroup.injective
    exact (hmap x).trans ((congrArg (fun z : X₂ => MulAction.stabilizer P₂ z.val) hxy).trans
      (hmap y).symm)
  · intro y
    have heinv : ∀ z, arithmeticProjection sigma π₁ (e.symm z) =
        arithmeticProjection sigma π₂ z := by
      intro z
      simpa only [e.apply_symm_apply] using (he (e.symm z)).symm
    obtain ⟨x, hx, -⟩ := exists_unique_firstCoverClosedPoint_of_markedSigma
      k κ Ω₂ Ω₁ c₂ c₁ j₂ j₁ sigma p hpSigma q hpq e.symm heinv
        hhyperbolic₂ hhyperbolic₁ y
    rw [firstEquivOfMarked_symm sigma π₁ π₂ e he heinv] at hx
    have hcomp : (e₁).toMonoidHom.comp (e₁).symm.toMonoidHom = MonoidHom.id P₂ := by
      ext z
      exact (e₁).apply_symm_apply z
    have hxy : (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom =
        MulAction.stabilizer P₂ y.val := by
      rw [← hx, Subgroup.map_map, hcomp, Subgroup.map_id]
    exact ⟨x, Subtype.ext (firstCoverNormalizationPoint_eq_of_stabilizer_eq
      k κ Ω₂ c₂ j₂ hhyperbolic₂ (f x).val y.val (f x).property y.property
        ((hmap x).symm.trans hxy))⟩

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original closed-point equivalence, including boundary and every
closed residue degree, reconstructed from the same marked mixed map. -/
def firstCoverClosedPointEquivOfMarkedSigma : X₁ ≃ X₂ :=
  Equiv.ofBijective f (firstCoverClosedPointMapOfMarkedSigma_bijective
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The reconstructed equivalence is equivariant for the original full
first map, since that map preserves conjugation of the same stabilizers. -/
theorem firstCoverClosedPointMapOfMarkedSigma_smul (γ : P₁) (x : X₁) :
    f (γ • x) = e₁ γ • f x := by
  have hmap := firstCoverClosedPointMapOfMarkedSigma_decomposition
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  apply Subtype.ext
  apply firstCoverNormalizationPoint_eq_of_stabilizer_eq k κ Ω₂ c₂ j₂ hhyperbolic₂
    (f (γ • x)).val (e₁ γ • f x).val (f (γ • x)).property (e₁ γ • f x).property
  calc
    MulAction.stabilizer P₂ (f (γ • x)).val =
        (MulAction.stabilizer P₁ (γ • x).val).map (e₁).toMonoidHom := (hmap (γ • x)).symm
    _ = ((MulAction.stabilizer P₁ x.val).map (MulAut.conj γ).toMonoidHom).map
        (e₁).toMonoidHom := by
      rw [show (γ • x).val = γ • x.val from rfl,
        MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    _ = ((MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom).map
        (MulAut.conj (e₁ γ)).toMonoidHom :=
      subgroup_map_conj_comm (MulAction.stabilizer P₁ x.val) (e₁).toMonoidHom γ
    _ = (MulAction.stabilizer P₂ (f x).val).map (MulAut.conj (e₁ γ)).toMonoidHom :=
      congrArg (fun D => D.map (MulAut.conj (e₁ γ)).toMonoidHom) (hmap x)
    _ = MulAction.stabilizer P₂ (e₁ γ • f x).val :=
      (MulAction.stabilizer_smul_eq_stabilizer_map_conj (e₁ γ) (f x).val).symm

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The reconstruction endpoint: the unique equivalence of all actual
closed first-cover points preserving every full decomposition subgroup and
equivariant for the same first map induced by the original marked map. -/
theorem exists_unique_firstCoverClosedEquiv_of_markedSigma :
    ∃! F : X₁ ≃ X₂,
      (∀ x : X₁, (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom =
        MulAction.stabilizer P₂ (F x).val) ∧
      ∀ (γ : P₁) (x : X₁), F (γ • x) = e₁ γ • F x := by
  let F := firstCoverClosedPointEquivOfMarkedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  have hmap := firstCoverClosedPointMapOfMarkedSigma_decomposition
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  refine ⟨F, ⟨hmap, firstCoverClosedPointMapOfMarkedSigma_smul
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂⟩, ?_⟩
  intro F' hF'
  apply Equiv.ext
  intro x
  exact Subtype.ext (firstCoverNormalizationPoint_eq_of_stabilizer_eq
    k κ Ω₂ c₂ j₂ hhyperbolic₂ (F' x).val (F x).val (F' x).property (F x).property
      ((hF'.1 x).symm.trans (hmap x)))

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Any actual equivariant equivalence for the same original first map
is the reconstructed closed-point map. Equivariance identifies its full
stabilizers, and original separatedness identifies each point. -/
theorem firstCoverClosedPointEquiv_eq_of_equivariant
    (F : X₁ ≃ X₂)
    (hF : ∀ (γ : P₁) (x : X₁), F (γ • x) = e₁ γ • F x) :
    F = firstCoverClosedPointEquivOfMarkedSigma
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ := by
  have hmap (x : X₁) : (MulAction.stabilizer P₁ x.val).map (e₁).toMonoidHom =
      MulAction.stabilizer P₂ (F x).val := by
    ext δ
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact congrArg Subtype.val ((hF γ x).symm.trans (congrArg F (Subtype.ext hγ)))
    · intro hδ
      refine ⟨(e₁).symm δ, ?_, (e₁).apply_symm_apply δ⟩
      have hfix : (e₁).symm δ • x = x := by
        apply F.injective
        rw [hF, (e₁).apply_symm_apply]
        exact Subtype.ext hδ
      exact congrArg Subtype.val hfix
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact firstCoverNormalizationPoint_eq_of_stabilizer_eq
    k κ Ω₂ c₂ j₂ hhyperbolic₂ (F x).val (f x).val (F x).property (f x).property
      ((hmap x).symm.trans (firstCoverClosedPointMapOfMarkedSigma_decomposition
        k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x))

end AnabelianGeometry.FiniteField
