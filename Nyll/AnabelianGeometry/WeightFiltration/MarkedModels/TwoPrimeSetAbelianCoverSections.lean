module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticAbelianMarked
public import Nyll.ProCGroups.ProC.MatchedAbelianCoverSections

/-! # Cofinal open arithmetic sections and their finite geometric deck groups -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass
open scoped IsMulCommutative

universe u v

variable (sigma sigma' : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]

local notation "D" => π.toMonoidHom.ker
local notation "Q" => ArithmeticQuotient sigma sigma' π.toMonoidHom.ker
local notation "B" => ArithmeticAbelianQuotient sigma sigma' π
local notation "p" => arithmeticAbelianProjection sigma sigma' π
local notation "A" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticAbelianProjection sigma sigma' π))

local instance mixedGeometricKernel_compact :
    CompactSpace (arithmeticProjection sigma sigma' π).toMonoidHom.ker :=
  Function.Surjective.compactSpace (geometricKernelMap sigma sigma' π).continuous_toFun
    (geometricKernelMap_surjective sigma sigma' π)

section OpenDeck

variable [TotallyDisconnectedSpace P]

/-- The original geometric group maps onto the geometric kernel of the first arithmetic quotient. -/
def abelianFirstGeometricMap : D →ₜ* A :=
  (ContinuousMonoidHom.toContinuousMonoidHom (arithmeticAbelianGeometricEquiv sigma sigma' π)).comp
    (AbelianProSigmaQuotient.mk sigma' D)

/-- This geometric map is the original arithmetic quotient map on representatives. -/
@[simp] theorem abelianFirstGeometricMap_val (d : D) :
    (abelianFirstGeometricMap sigma sigma' π d).val = arithmeticAbelianMk sigma sigma' π d.val :=
  arithmeticAbelianGeometricEquiv_apply_mk sigma sigma' π d

/-- Every first geometric class has an original geometric representative. -/
theorem abelianFirstGeometricMap_surjective :
    Function.Surjective (abelianFirstGeometricMap sigma sigma' π) :=
  (arithmeticAbelianGeometricEquiv sigma sigma' π).surjective.comp
    (AbelianProSigmaQuotient.surjective_mk sigma' D)

local instance firstGeometricKernel_compact : CompactSpace A :=
  Function.Surjective.compactSpace (abelianFirstGeometricMap sigma sigma' π).continuous_toFun
    (abelianFirstGeometricMap_surjective sigma sigma' π)

variable (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))

/-- The deck group cut out by `U` on the actual first geometric kernel. -/
abbrev AbelianFirstOpenDeck := A ⧸ (geometricCoverOpenNormal p U : Subgroup A)

/-- The first open deck group is finite. -/
instance abelianFirstOpenDeck_finite : Finite (AbelianFirstOpenDeck sigma sigma' π U) :=
  OpenNormalSubgroup.quotientFinite (geometricCoverOpenNormal p U)

/-- The first open deck group is abelian. -/
instance abelianFirstOpenDeck_isMulCommutative :
    IsMulCommutative (AbelianFirstOpenDeck sigma sigma' π U) := by
  let : IsMulCommutative A :=
    arithmeticFirstProjection_ker_isMulCommutative (arithmeticProjection sigma sigma' π)
  apply IsMulCommutative.of_comm
  intro a b
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (geometricCoverOpenNormal p U : Subgroup A) a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (geometricCoverOpenNormal p U : Subgroup A) b
  let f := QuotientGroup.mk' (geometricCoverOpenNormal p U : Subgroup A)
  change f x * f y = f y * f x
  rw [← map_mul, ← map_mul, mul_comm x y]

/-- The finite deck group lies in the outer prime class `sigma'`. -/
theorem abelianFirstOpenDeck_sigmaGroup :
    sigmaGroup sigma' (AbelianFirstOpenDeck sigma sigma' π U) :=
  HasOpenNormalBasisInClass.quotient_mem (sigmaGroup_formation sigma')
    ((AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma' D).ofContinuousMulEquiv
      (arithmeticAbelianGeometricEquiv sigma sigma' π))
    (geometricCoverOpenNormal p U)

/-- The original open geometric subgroup defined by the same first arithmetic section. -/
def abelianFirstOpenDeckOriginalKernel : OpenNormalSubgroup D :=
  OpenNormalSubgroup.comap (abelianFirstGeometricMap sigma sigma' π).toMonoidHom
    (abelianFirstGeometricMap sigma sigma' π).continuous_toFun (geometricCoverOpenNormal p U)

/-- The finite deck group defined on the original geometric fundamental group. -/
abbrev AbelianFirstOpenDeckOriginal := D ⧸
  (abelianFirstOpenDeckOriginalKernel sigma sigma' π U : Subgroup D)

/-- The finite original geometric deck quotient is the actual intrinsic first deck quotient. -/
def abelianFirstOpenDeckOriginalEquiv :
    AbelianFirstOpenDeckOriginal sigma sigma' π U ≃ₜ*
      AbelianFirstOpenDeck sigma sigma' π U := by
  let H := geometricCoverOpenNormal p U
  let f := (OpenNormalSubgroup.quotientProj H).comp (abelianFirstGeometricMap sigma sigma' π)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective (H : Subgroup A)).comp
      (abelianFirstGeometricMap_surjective sigma sigma' π)
  have hk : f.toMonoidHom.ker =
      (abelianFirstOpenDeckOriginalKernel sigma sigma' π U : Subgroup D) := by
    ext d
    change QuotientGroup.mk' (H : Subgroup A) (abelianFirstGeometricMap sigma sigma' π d) = 1 ↔
      abelianFirstGeometricMap sigma sigma' π d ∈ (H : Subgroup A)
    exact QuotientGroup.eq_one_iff (abelianFirstGeometricMap sigma sigma' π d)
  let e := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf)
  exact { e with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- The original geometric deck comparison uses the original geometric representatives. -/
@[simp] theorem abelianFirstOpenDeckOriginalEquiv_apply_mk (d : D) :
    abelianFirstOpenDeckOriginalEquiv sigma sigma' π U
        (QuotientGroup.mk' (abelianFirstOpenDeckOriginalKernel sigma sigma' π U : Subgroup D) d) =
      QuotientGroup.mk' (geometricCoverOpenNormal p U : Subgroup A)
        (abelianFirstGeometricMap sigma sigma' π d) := rfl

/-- The original geometric deck quotient also belongs to the outer prime class. -/
theorem abelianFirstOpenDeckOriginal_sigmaGroup :
    sigmaGroup sigma' (AbelianFirstOpenDeckOriginal sigma sigma' π U) :=
  (sigmaGroup sigma').mem_of_mulEquiv
    (abelianFirstOpenDeckOriginalEquiv sigma sigma' π U).symm.toMulEquiv
    (abelianFirstOpenDeck_sigmaGroup sigma sigma' π U)

/-- The original geometric quotient is finite. -/
instance abelianFirstOpenDeckOriginal_finite :
    Finite (AbelianFirstOpenDeckOriginal sigma sigma' π U) :=
  OpenNormalSubgroup.quotientFinite (abelianFirstOpenDeckOriginalKernel sigma sigma' π U)

/-- The original geometric quotient is abelian. -/
instance abelianFirstOpenDeckOriginal_isMulCommutative :
    IsMulCommutative (AbelianFirstOpenDeckOriginal sigma sigma' π U) := by
  let e := abelianFirstOpenDeckOriginalEquiv sigma sigma' π U
  apply IsMulCommutative.of_comm
  intro x y
  apply e.injective
  rw [map_mul, map_mul, mul_comm (e x) (e y)]

end OpenDeck

section Cofinality

variable [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space Γ]

local instance abelianFirst_totallyDisconnectedSpace : TotallyDisconnectedSpace B := by
  let E := (arithmeticProjection sigma sigma' π).toMonoidHom.ker
  change TotallyDisconnectedSpace (Q ⧸ arithmeticFirstKernel E)
  exact totallyDisconnectedSpace_quotient_closedNormal (arithmeticFirstKernel E)
    (arithmeticFirstKernel_isClosed E)

/-- The normal intersections defining geometric deck quotients are cofinal in the first kernel. -/
theorem exists_cofinal_abelianFirstCoverSection (H : OpenSubgroup A) :
    ∃ U : OpenNormalSubgroup B, (geometricCoverOpenNormal p U : Subgroup A) ≤ H.toSubgroup := by
  let D₀ : ClosedSubgroup B := ⟨A, ContinuousMonoidHom.isClosed_ker p⟩
  exact exists_openNormalSubgroup_inter_closedSubgroup_le D₀ H

end Cofinality

/-- The actual open mixed arithmetic subgroup for an intermediate geometric cover. -/
def abelianFirstIntermediateMixed (U : OpenNormalSubgroup B) (H : Subgroup A) : OpenSubgroup Q :=
  (intermediateCoverOpenSubgroup p U H).comap
    (arithmeticAbelianFirstMk sigma sigma' π).toMonoidHom
    (arithmeticAbelianFirstMk sigma sigma' π).continuous_toFun

/-- The original open arithmetic group of an intermediate first-quotient cover. -/
def abelianFirstIntermediateOriginal (U : OpenNormalSubgroup B) (H : Subgroup A) : OpenSubgroup P :=
  (intermediateCoverOpenSubgroup p U H).comap (arithmeticAbelianMk sigma sigma' π).toMonoidHom
    (arithmeticAbelianMk sigma sigma' π).continuous_toFun

/-- The original geometric group of the intermediate arithmetic cover is the indicated preimage. -/
theorem abelianFirstIntermediateOriginal_geometric [TotallyDisconnectedSpace P]
    (U : OpenNormalSubgroup B) (H : Subgroup A)
    (hH : (geometricCoverOpenNormal p U : Subgroup A) ≤ H) :
    Subgroup.comap (Subgroup.subtype D)
        (abelianFirstIntermediateOriginal sigma sigma' π U H : Subgroup P) =
      H.comap (abelianFirstGeometricMap sigma sigma' π).toMonoidHom := by
  ext d
  change arithmeticAbelianMk sigma sigma' π d.val ∈
    (intermediateCoverOpenSubgroup p U H : Subgroup B) ↔
      abelianFirstGeometricMap sigma sigma' π d ∈ H
  rw [← abelianFirstGeometricMap_val]
  change abelianFirstGeometricMap sigma sigma' π d ∈
    (intermediateCoverOpenSubgroup p U H : Subgroup B).comap (Subgroup.subtype A) ↔ _
  rw [intermediateCoverOpenSubgroup_geometric p U H hH]

section MatchedCovers

variable {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
  (π' : P' →ₜ* Γ) [CompactSpace π'.toMonoidHom.ker]

local notation "B'" => ArithmeticAbelianQuotient sigma sigma' π'
local notation "Q'" => ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker
local notation "p'" => arithmeticAbelianProjection sigma sigma' π'
local notation "A'" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticAbelianProjection sigma sigma' π'))

variable (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)

local notation "e₁" => arithmeticAbelianEquivOfMarked sigma sigma' π π' e he

/-- The geometric kernel comparison is the restriction of the marked first arithmetic comparison. -/
def abelianFirstGeometricEquivOfMarked : A ≃ₜ* A' :=
  kernelContinuousMulEquiv e₁ (ContinuousMonoidHom.toMonoidHom p)
    (ContinuousMonoidHom.toMonoidHom p')
    (arithmeticAbelianEquivOfMarked_over_base sigma sigma' π π' e he)

local notation "eA" => abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he

/-- A matched open normal section is transported by the actual first arithmetic isomorphism. -/
def abelianFirstCoverSectionOfMarked (U : OpenNormalSubgroup B) : OpenNormalSubgroup B' :=
  OpenNormalSubgroup.map (ContinuousMonoidHom.toContinuousMonoidHom e₁)
    (ContinuousMulEquiv.toHomeomorph e₁).isOpenMap (ContinuousMulEquiv.surjective e₁) U

variable (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))

/-- The marked arithmetic comparison restricts to the two matched open normal sections. -/
def abelianFirstCoverSectionEquivOfMarked :
    U.toOpenSubgroup ≃ₜ*
      (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U).toOpenSubgroup :=
  subgroupMapContinuousMulEquiv e₁ (U : Subgroup B)

/-- The matched first open normal sections have the same image in the original arithmetic group. -/
theorem abelianFirstCoverSectionOfMarked_over_base :
    Subgroup.map (ContinuousMonoidHom.toMonoidHom p')
        (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U : Subgroup B') =
      Subgroup.map (ContinuousMonoidHom.toMonoidHom p) (U : Subgroup B) := by
  let F := e₁
  change ((U : Subgroup B).map F.toMonoidHom).map (ContinuousMonoidHom.toMonoidHom p') = _
  have hcomp : (ContinuousMonoidHom.toMonoidHom p').comp F.toMonoidHom =
      ContinuousMonoidHom.toMonoidHom p :=
    MonoidHom.ext (arithmeticAbelianEquivOfMarked_over_base sigma sigma' π π' e he)
  rw [Subgroup.map_map, hcomp]

/-- The geometric intersection of an open normal section is preserved under transport. -/
theorem abelianFirstCoverSectionOfMarked_geometric :
    Subgroup.map (ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.toContinuousMonoidHom eA))
        (geometricCoverOpenNormal p U : Subgroup A) =
      (geometricCoverOpenNormal p' (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U) :
        Subgroup A') := by
  let F := e₁
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change F a.val ∈ (U : Subgroup B).map F.toMonoidHom
    exact ⟨a.val, ha, rfl⟩
  · intro hb
    change b.val ∈ (U : Subgroup B).map F.toMonoidHom at hb
    obtain ⟨a, ha, h⟩ := hb
    have hlabel : a ∈ A := by
      change p a = 1
      rw [← arithmeticAbelianEquivOfMarked_over_base sigma sigma' π π' e he a]
      change p' (F.toMonoidHom a) = 1
      rw [h]
      exact b.property
    exact ⟨⟨a, hlabel⟩, ha, Subtype.ext h⟩

/-- The matched open sections induce the isomorphism of their actual finite deck groups. -/
def abelianFirstOpenDeckEquivOfMarked :
    AbelianFirstOpenDeck sigma sigma' π U ≃ₜ*
      AbelianFirstOpenDeck sigma sigma' π'
        (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U) :=
  QuotientGroup.congrₜ (geometricCoverOpenNormal p U : Subgroup A)
    (geometricCoverOpenNormal p' (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U) :
      Subgroup A') eA
    (abelianFirstCoverSectionOfMarked_geometric sigma sigma' π π' e he U)

/-- The pullback to the actual mixed group of an intermediate arithmetic cover
is transported by the original marked mixed isomorphism. -/
theorem abelianFirstIntermediateMixed_map (H : Subgroup A) :
    Subgroup.map e.toMonoidHom (abelianFirstIntermediateMixed sigma sigma' π U H : Subgroup Q) =
      (abelianFirstIntermediateMixed sigma sigma' π'
        (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U)
        (H.map (ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.toContinuousMonoidHom eA))) :
          Subgroup Q') := by
  let F := e₁
  let K := eA
  let W := intermediateCoverOpenSubgroup p U H
  let W' := intermediateCoverOpenSubgroup p'
    (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U) (H.map K.toMonoidHom)
  let f := arithmeticAbelianFirstMk sigma sigma' π
  let f' := arithmeticAbelianFirstMk sigma sigma' π'
  have hW : (W : Subgroup B).map F.toMonoidHom = W'.toSubgroup := by
    change ((U : Subgroup B) ⊔ H.map (Subgroup.subtype A)).map F.toMonoidHom =
      (U : Subgroup B).map F.toMonoidHom ⊔ (H.map K.toMonoidHom).map (Subgroup.subtype A')
    have hsubtype : (Subgroup.subtype A').comp K.toMonoidHom =
        F.toMonoidHom.comp (Subgroup.subtype A) := rfl
    rw [Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map, hsubtype]
  have hf (g : Q) : F (f g) = f' (e g) :=
    arithmeticAbelianEquivOfMarked_apply_firstMk sigma sigma' π π' e he g
  change Subgroup.map e.toMonoidHom (W.toSubgroup.comap f.toMonoidHom) =
    W'.toSubgroup.comap f'.toMonoidHom
  ext g'
  constructor
  · rintro ⟨g, hg, rfl⟩
    change f' (e g) ∈ W'.toSubgroup
    rw [← hf, ← hW]
    exact ⟨f g, hg, rfl⟩
  · intro hg'
    obtain ⟨g, rfl⟩ := e.surjective g'
    change f' (e g) ∈ W'.toSubgroup at hg'
    rw [← hf, ← hW] at hg'
    obtain ⟨x, hx, hxg⟩ := hg'
    refine ⟨g, ?_, rfl⟩
    change f g ∈ W.toSubgroup
    rw [← F.injective hxg]
    exact hx

end MatchedCovers

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
