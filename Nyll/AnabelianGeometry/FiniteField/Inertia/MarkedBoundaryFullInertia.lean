/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.MarkedConstantBoundaryDisplacement
public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedBoundaryInertiaDirections
public import Nyll.AnabelianGeometry.FiniteField.PointSections.ArithmeticAbelianizationDisplacement
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricFrobeniusCosetPresentation
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorFirstCoverDecomposition
public import Nyll.ProCGroups.Abelian.AbelianizedGeometricPreimage
public import Nyll.ProCGroups.Abelian.CoherentDisplacementFamilies
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint
public import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupTopology
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Full original boundary inertia from all actual constant degrees

For every positive degree an actual finite constant field inside the fixed
closure supplies a comparison modulo the corresponding Frobenius
displacement. The target is one of the same finite family of original
rational boundary inertia subgroups. Their first abelianized directions
distinguish the indices, so the comparisons at every degree have the same
target index. Intersecting all positive-power displacement sums recovers
the entire original inertia, including its wild part.

The same target is the one already characterized by its original maximal
Frobenius coset. Thus full inertia and the whole Frobenius coset are both
preserved by the same first map induced by the original marked mixed map.
The rationality hypothesis on the target boundary is discharged later by
an actual finite constant extension of both original curves.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open scoped IsMulCommutative

namespace AnabelianGeometry.FiniteField

open ArithmeticSection CuspCosetGeometry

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
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))
local notation "A₁" =>
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₁)))
local notation "A₂" =>
  (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (arithmeticFirstProjection π₂)))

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

variable
  (hAll₂ : ∀ x : C₂, IsClosed ({x} : Set C₂) → x ∉ Set.range j₂ →
    ∃ Q : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of k))) c₂,
      Q.val (IsLocalRing.closedPoint k) = x)

include hpSigma hpq hAll₂ in
/-- Each positive Frobenius power is obtained from an actual finite
constant field of that exact degree inside the original closure. -/
private theorem exists_rationalBoundary_displacement_map_at_power
    (P : RationalBoundaryPointOfOpen k c₁ j₁) (d : P₁)
    (hd : arithmeticFirstProjection π₁ d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
    (n : ℕ+) :
    ∃ Q : RationalBoundaryPointOfOpen k c₂ j₂,
      (rationalFirstCoverInertia k κ Ω₁ c₁ j₁ P.val ⊔
          conjugationDifferenceImage A₁ (d ^ (n : ℕ))).map (e₁).toMonoidHom =
        rationalFirstCoverInertia k κ Ω₂ c₂ j₂ Q.val ⊔
          conjugationDifferenceImage A₂ ((e₁ d) ^ (n : ℕ)) := by
  have : NeZero (n : ℕ) := ⟨Nat.ne_of_gt n.property⟩
  let D := FunctionField.finiteConstantsInClosure k κ (n : ℕ)
  let E := D.toIntermediateField
  have : FiniteDimensional k E := D.finiteDimensional
  have : Finite E := Module.finite_of_finite k
  let : Fintype E := Fintype.ofFinite E
  have : IsSepClosure E κ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable k E κ⟩
  have : IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
    constantField_specMap_isFiniteEtale k E
  let G : OpenSubgroup Gal(κ/k) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  let a : G ≃ₜ* Gal(κ/E) := KummerTheory.fixingSubgroupContinuousEquiv E
  have ha : ∀ (σ : G) (x : κ), a σ x = (σ : Gal(κ/k)) x := fun _ _ => rfl
  have hdegree : Module.finrank k E = (n : ℕ) :=
    FunctionField.finrank_finiteConstantsInClosure k κ (n : ℕ)
  obtain ⟨Q, hQ⟩ := exists_rationalBoundary_displacement_map_at_degree
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he E G rfl a ha hAll₂ P d hd
  exact ⟨Q, hdegree ▸ hQ⟩

include hpSigma hpq hAll₂ in
/-- All actual constant degrees recover the same full original inertia
subgroup. The index is forced by the first abelianized direction, and its
whole native Frobenius coset is preserved by the same marked first map. -/
theorem exists_unique_rationalBoundary_fullInertia_coset_image_of_markedSigma
    (P : RationalBoundaryPointOfOpen k c₁ j₁) :
    ∃! Q : RationalBoundaryPointOfOpen k c₂ j₂,
      ((rationalFirstCoverInertia k κ Ω₁ c₁ j₁ P.val).map (e₁).toMonoidHom =
        rationalFirstCoverInertia k κ Ω₂ c₂ j₂ Q.val) ∧
      ((TopologicalAbelianization.congr e₁) ''
          coset (rationalFirstCoverAbelianFrobenius k κ Ω₁ c₁ j₁ P.val)
            (rationalFirstCoverAbelianInertia k κ Ω₁ c₁ j₁ P.val) =
        coset (rationalFirstCoverAbelianFrobenius k κ Ω₂ c₂ j₂ Q.val)
          (rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ Q.val)) := by
  have : TotallyDisconnectedSpace P₂ :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel (π₂).toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed (π₂).toMonoidHom.ker)
  let I : Unit → Subgroup P₁ := fun _ => rationalFirstCoverInertia k κ Ω₁ c₁ j₁ P.val
  let J : RationalBoundaryPointOfOpen k c₂ j₂ → Subgroup P₂ :=
    fun Q => rationalFirstCoverInertia k κ Ω₂ c₂ j₂ Q.val
  let d : P₁ := (rationalFirstCoverFrobenius k κ Ω₁ c₁ j₁ P.val).val
  have hd : arithmeticFirstProjection π₁ d = FiniteField.frobeniusAlgEquivOfAlgebraic k κ :=
    rationalFirstCoverFrobenius_arithmetic k κ Ω₁ c₁ j₁ P.val
  have hd₂ : arithmeticFirstProjection π₂ (e₁ d) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ :=
    (firstEquivOfMarked_over_base sigma π₁ π₂ e he d).trans hd
  have hA : (A₁).map (e₁).toMonoidHom = A₂ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (firstEquivOfMarked_over_base sigma π₁ π₂ e he y).trans hy
    · intro hx
      obtain ⟨y, rfl⟩ := (e₁).surjective x
      exact ⟨y, (firstEquivOfMarked_over_base sigma π₁ π₂ e he y).symm.trans hx, rfl⟩
  have hI (i : Unit) : IsClosed (I i : Set P₁) :=
    (firstCoverNormalizationPoint_decomposition_isCompact j₁ Ω₁ π₁
      (rationalFirstCoverPoint k κ Ω₁ c₁ j₁ P.val)).isClosed.inter
        (ProCGroups.ContinuousMonoidHom.isClosed_ker (arithmeticFirstProjection π₁))
  have hJ (Q : RationalBoundaryPointOfOpen k c₂ j₂) : IsClosed (J Q : Set P₂) :=
    (firstCoverNormalizationPoint_decomposition_isCompact j₂ Ω₂ π₂
      (rationalFirstCoverPoint k κ Ω₂ c₂ j₂ Q.val)).isClosed.inter
        (ProCGroups.ContinuousMonoidHom.isClosed_ker (arithmeticFirstProjection π₂))
  have hseparate : Function.Injective
      (fun Q => J Q ⊔ conjugationDifferenceImage A₂ (e₁ d)) := by
    intro Q R hQR
    apply rationalBoundaryAbelianInertia_injective k κ Ω₂ c₂ j₂
    have hpre : abelianizedGeometricPreimage A₂ (J Q) =
        abelianizedGeometricPreimage A₂ (J R) :=
      (finiteField_abelianizedGeometricPreimage_eq k κ (arithmeticFirstProjection π₂)
        (e₁ d) hd₂ (J Q) inf_le_right).trans
      (hQR.trans (finiteField_abelianizedGeometricPreimage_eq k κ
        (arithmeticFirstProjection π₂) (e₁ d) hd₂ (J R) inf_le_right).symm)
    have himage := congrArg (fun H : Subgroup P₂ =>
      H.map (TopologicalAbelianization.mk P₂)) hpre
    rw [abelianizedGeometricPreimage_map_mk A₂ (J Q) inf_le_right,
      abelianizedGeometricPreimage_map_mk A₂ (J R) inf_le_right] at himage
    exact himage
  have hmatch : ∀ (n : ℕ+) (i : Unit), ∃ Q : RationalBoundaryPointOfOpen k c₂ j₂,
      (I i ⊔ conjugationDifferenceImage A₁ (d ^ (n : ℕ))).map (e₁).toMonoidHom =
        J Q ⊔ conjugationDifferenceImage A₂ ((e₁ d) ^ (n : ℕ)) := by
    intro n _
    exact exists_rationalBoundary_displacement_map_at_power
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hAll₂ P d hd n
  obtain ⟨Q, hQ, hunique⟩ := exists_unique_map_closedSubgroup_of_displacement_families
    A₁ A₂ e₁ hA I J hI hJ d hseparate hmatch ()
  obtain ⟨Q₀, hQ₀, -⟩ := exists_unique_rationalBoundary_coset_image_of_markedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he P
  have hdir : (rationalFirstCoverAbelianInertia k κ Ω₁ c₁ j₁ P.val).map
      (TopologicalAbelianization.congr e₁).toMonoidHom =
        rationalFirstCoverAbelianInertia k κ Ω₂ c₂ j₂ Q.val := by
    change ((I ()).map (TopologicalAbelianization.mk P₁)).map
      (TopologicalAbelianization.congr e₁).toMonoidHom =
        (J Q).map (TopologicalAbelianization.mk P₂)
    rw [abelianizedSubgroup_map_congr, hQ]
  have hQ₀Q : Q₀ = Q := rationalBoundaryAbelianInertia_injective k κ Ω₂ c₂ j₂
    (hQ₀.2.symm.trans hdir)
  refine ⟨Q, ⟨hQ, hQ₀Q ▸ hQ₀.1⟩, ?_⟩
  intro R hR
  exact hunique R hR.1

end AnabelianGeometry.FiniteField
