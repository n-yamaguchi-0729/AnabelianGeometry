/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Inertia.MarkedBoundaryFullInertia
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.FrobeniusInertiaDecomposition
public import Nyll.AnabelianGeometry.FiniteField.Frobenius.GeometricFrobeniusCosetPresentation
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverRationalPointOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.InteriorFirstCoverDecomposition
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.Abelian.ConjugationDifferenceIntersection
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Original boundary decomposition groups over rational constants

The same marked map recovers the entire native inertia and the native
Frobenius coset. Their proved reconstruction theorem supplies a geometric
conjugator between the actual compact decomposition subgroups. Applying
the inverse conjugator to the selected target normalization point gives
an actual point with exact decomposition equality for the original map.

Every other original lift of the same rational center is reached by the
actual geometric first kernel. Transporting that action extends the result
from selected lifts to every original boundary point with rational center.
When both original boundaries are rational, this handles all their closed
first-cover points. No target point, decomposition equality, or compatible
conjugator is assumed.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

private theorem map_inf_arithmeticKernel
    {P Q Γ : Type*} [Group P] [Group Q] [Group Γ]
    (π : P →* Γ) (π' : Q →* Γ) (e : P ≃* Q)
    (he : ∀ x, π' (e x) = π x) (D : Subgroup P) :
    D.map e.toMonoidHom ⊓ π'.ker = (D ⊓ π.ker).map e.toMonoidHom := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxπ⟩
    exact ⟨x, ⟨hx, (he x).symm.trans hxπ⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxπ⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (he x).trans hxπ⟩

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
local notation "P₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "P₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))
local notation "D₁" => MulAction.stabilizer P₁
local notation "D₂" => MulAction.stabilizer P₂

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
local notation "he₁" => firstEquivOfMarked_over_base sigma π₁ π₂ e he

include hpSigma hpq in
/-- The selected lift of every actual rational boundary point has a
target actual closed boundary point with exactly its decomposition image
under the original induced first-quotient map. -/
theorem exists_firstCoverBoundaryPoint_of_markedSigma_selectedRational
    (hAll₂ : ∀ z : C₂, IsClosed ({z} : Set C₂) → z ∉ Set.range j₂ →
      ∃ Q : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of k))) c₂,
        Q.val (IsLocalRing.closedPoint k) = z)
    (P : RationalBoundaryPointOfOpen k c₁ j₁) :
    ∃ y : FirstCoverNormalizationPoint j₂ Ω₂ π₂,
      IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ y} : Set C₂) ∧
      firstCoverNormalizationBase j₂ Ω₂ π₂ y ∉ Set.range j₂ ∧
      (D₁ (rationalFirstCoverPoint k κ Ω₁ c₁ j₁ P.val)).map (e₁).toMonoidHom = D₂ y := by
  let : Fintype k := Fintype.ofFinite k
  have : TotallyDisconnectedSpace P₂ :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (arithmeticFirstKernel (π₂).toMonoidHom.ker)
      (arithmeticFirstKernel_isClosed (π₂).toMonoidHom.ker)
  obtain ⟨Q, ⟨hI, hcoset⟩, -⟩ :=
    exists_unique_rationalBoundary_fullInertia_coset_image_of_markedSigma
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hAll₂ P
  let xP := rationalFirstCoverPoint k κ Ω₁ c₁ j₁ P.val
  let xQ := rationalFirstCoverPoint k κ Ω₂ c₂ j₂ Q.val
  let D := D₁ xP
  let H := D.map (e₁).toMonoidHom
  let J := D₂ xQ
  have hDcompact : IsCompact (D : Set P₁) :=
    firstCoverNormalizationPoint_decomposition_isCompact j₁ Ω₁ π₁ xP
  have : CompactSpace D := isCompact_iff_compactSpace.mp hDcompact
  have : CompactSpace H := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact (e₁ '' (D : Set P₁))
    exact hDcompact.image (e₁).continuous_toFun
  have : CompactSpace J := isCompact_iff_compactSpace.mp
    (firstCoverNormalizationPoint_decomposition_isCompact j₂ Ω₂ π₂ xQ)
  have hkernel : H ⊓ (arithmeticFirstProjection π₂).toMonoidHom.ker =
      J ⊓ (arithmeticFirstProjection π₂).toMonoidHom.ker := by
    rw [map_inf_arithmeticKernel (arithmeticFirstProjection π₁).toMonoidHom
      (arithmeticFirstProjection π₂).toMonoidHom (e₁).toMulEquiv he₁ D]
    exact hI
  have hvalues : abelianizedFrobeniusValues k κ (arithmeticFirstProjection π₂) H =
      abelianizedFrobeniusValues k κ (arithmeticFirstProjection π₂) J := by
    rw [← image_abelianizedFrobeniusValues_transport k κ
      (arithmeticFirstProjection π₁) D e₁ he₁]
    rw [rationalFirstCover_abelianizedFrobeniusValues_eq_coset k κ Ω₁ c₁ j₁ P.val,
      rationalFirstCover_abelianizedFrobeniusValues_eq_coset k κ Ω₂ c₂ j₂ Q.val]
    exact hcoset
  let d := e₁ (rationalFirstCoverFrobenius k κ Ω₁ c₁ j₁ P.val).val
  have hd : d ∈ H := ⟨(rationalFirstCoverFrobenius k κ Ω₁ c₁ j₁ P.val).val,
    (rationalFirstCoverFrobenius k κ Ω₁ c₁ j₁ P.val).property, rfl⟩
  have hdπ : arithmeticFirstProjection π₂ d =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ :=
    (he₁ (rationalFirstCoverFrobenius k κ Ω₁ c₁ j₁ P.val).val).trans
      (rationalFirstCoverFrobenius_arithmetic k κ Ω₁ c₁ j₁ P.val)
  obtain ⟨a, ha⟩ :=
    finiteField_exists_geometric_conjugate_of_inertia_eq_of_abelianizedFrobeniusValues_eq
      k κ (arithmeticFirstProjection π₂) H J hkernel hvalues d hd hdπ
  let y := (a : P₂)⁻¹ • xQ
  have hybase : firstCoverNormalizationBase j₂ Ω₂ π₂ y =
      Q.val.val (IsLocalRing.closedPoint k) := by
    rw [firstCoverNormalizationBase_smul, rationalFirstCoverPoint_base]
  have hDy : H = D₂ y := by
    apply Subgroup.map_injective (f := (MulAut.conj (a : P₂)).toMonoidHom)
      (MulAut.conj (a : P₂)).injective
    rw [ha, ← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    change J = D₂ ((a : P₂) • ((a : P₂)⁻¹ • xQ))
    rw [← mul_smul, mul_inv_cancel, one_smul]
  refine ⟨y, ?_, ?_, hDy⟩
  · rw [hybase]
    exact rationalPoint_center_isClosed k c₂ Q.val
  · rw [hybase]
    exact Q.property

include hpSigma hpq in
/-- The actual geometric-kernel orbit extends selected-lift recovery to
every original first-cover point over the same rational boundary center. -/
theorem exists_firstCoverBoundaryPoint_of_markedSigma_of_rationalCenter
    (hAll₂ : ∀ z : C₂, IsClosed ({z} : Set C₂) → z ∉ Set.range j₂ →
      ∃ Q : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of k))) c₂,
        Q.val (IsLocalRing.closedPoint k) = z)
    (P : RationalBoundaryPointOfOpen k c₁ j₁)
    (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁)
    (hx : firstCoverNormalizationBase j₁ Ω₁ π₁ x = P.val.val (IsLocalRing.closedPoint k)) :
    ∃ y : FirstCoverNormalizationPoint j₂ Ω₂ π₂,
      IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ y} : Set C₂) ∧
      firstCoverNormalizationBase j₂ Ω₂ π₂ y ∉ Set.range j₂ ∧
      (D₁ x).map (e₁).toMonoidHom = D₂ y := by
  let xP := rationalFirstCoverPoint k κ Ω₁ c₁ j₁ P.val
  obtain ⟨a, ha⟩ := firstCoverRationalPoint_exists_geometric_smul k κ Ω₁ c₁ j₁ P.val
    xP x (rationalFirstCoverPoint_base k κ Ω₁ c₁ j₁ P.val) hx
  obtain ⟨y, hyclosed, hyboundary, hDy⟩ :=
    exists_firstCoverBoundaryPoint_of_markedSigma_selectedRational
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hAll₂ P
  let z := e₁ (a : P₁) • y
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [firstCoverNormalizationBase_smul]
    exact hyclosed
  · rw [firstCoverNormalizationBase_smul]
    exact hyboundary
  · calc
      (D₁ x).map (e₁).toMonoidHom =
          ((D₁ xP).map (MulAut.conj (a : P₁)).toMonoidHom).map (e₁).toMonoidHom := by
        rw [← ha, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      _ = ((D₁ xP).map (e₁).toMonoidHom).map
          (MulAut.conj (e₁ (a : P₁))).toMonoidHom :=
        subgroup_map_conj_comm (D₁ xP) (e₁).toMonoidHom (a : P₁)
      _ = (D₂ y).map (MulAut.conj (e₁ (a : P₁))).toMonoidHom :=
        congrArg (fun J => J.map (MulAut.conj (e₁ (a : P₁))).toMonoidHom) hDy
      _ = D₂ z := (MulAction.stabilizer_smul_eq_stabilizer_map_conj
        (e₁ (a : P₁)) y).symm

include hpSigma hpq in
/-- Over constants where both original boundaries are rational, the
original marked map preserves every original closed boundary decomposition
group, with an actual target first-cover point. -/
theorem exists_firstCoverBoundaryPoint_of_markedSigma_of_rationalBoundaries
    (hAll₁ : ∀ z : C₁, IsClosed ({z} : Set C₁) → z ∉ Set.range j₁ →
      ∃ P : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of k))) c₁,
        P.val (IsLocalRing.closedPoint k) = z)
    (hAll₂ : ∀ z : C₂, IsClosed ({z} : Set C₂) → z ∉ Set.range j₂ →
      ∃ Q : NeronModelInfra.SchemeHomOver (𝟙 (Spec (.of k))) c₂,
        Q.val (IsLocalRing.closedPoint k) = z)
    (x : FirstCoverNormalizationPoint j₁ Ω₁ π₁)
    (hxclosed : IsClosed ({firstCoverNormalizationBase j₁ Ω₁ π₁ x} : Set C₁))
    (hxboundary : firstCoverNormalizationBase j₁ Ω₁ π₁ x ∉ Set.range j₁) :
    ∃ y : FirstCoverNormalizationPoint j₂ Ω₂ π₂,
      IsClosed ({firstCoverNormalizationBase j₂ Ω₂ π₂ y} : Set C₂) ∧
      firstCoverNormalizationBase j₂ Ω₂ π₂ y ∉ Set.range j₂ ∧
      (D₁ x).map (e₁).toMonoidHom = D₂ y := by
  obtain ⟨P, hP⟩ := hAll₁ (firstCoverNormalizationBase j₁ Ω₁ π₁ x) hxclosed hxboundary
  have hPboundary : P.val (IsLocalRing.closedPoint k) ∉ Set.range j₁ := by
    rw [hP]
    exact hxboundary
  exact exists_firstCoverBoundaryPoint_of_markedSigma_of_rationalCenter
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hAll₂ ⟨P, hPboundary⟩ x hP.symm

end AnabelianGeometry.FiniteField
