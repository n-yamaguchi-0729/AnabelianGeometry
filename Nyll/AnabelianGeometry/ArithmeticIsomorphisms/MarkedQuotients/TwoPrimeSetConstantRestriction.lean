module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.CorrectedConstantCoverMixed
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic

/-! # The two-prime-set quotient on actual finite constant covers -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.FiniteField.ArithmeticSection
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v w

variable (sigma sigma' : Set ℕ)
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P]

omit [CompactSpace P] in
/-- Mapping the two-prime-set arithmetic kernel of `D.subgroupOf H` along `H.subtype`
recovers the arithmetic kernel of `D`. -/
theorem arithmeticKernel_subgroupOf_map
    (D H : Subgroup P) [CompactSpace D] (hDH : D ≤ H) :
    (arithmeticKernel sigma sigma' (D.subgroupOf H)).map H.subtype =
      arithmeticKernel sigma sigma' D := by
  let e : D.subgroupOf H ≃ₜ* D := Subgroup.subgroupOfContinuousMulEquivOfLe hDH
  let : CompactSpace (D.subgroupOf H) := e.symm.toHomeomorph.compactSpace
  let C := FiniteGroupClass.abelianSigmaByAbelianSigma sigma sigma'
  have hC : FiniteGroupClass.Hereditary C :=
    FiniteGroupClass.Hereditary.of_subgroupClosed_isomClosed
      (FiniteGroupClass.abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed
      (FiniteGroupClass.isomClosed C)
  have hf := map_proCResidualCore_le_of_hom hC e.toMonoidHom e.continuous_toFun
  have hb := map_proCResidualCore_le_of_hom hC e.symm.toMonoidHom e.symm.continuous_toFun
  ext x
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨e d, hf ⟨d, hd, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨(e.symm d).val, ⟨e.symm d, hb ⟨d, hd, rfl⟩, rfl⟩, rfl⟩

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    {Γ' : Type w} [Group Γ'] [TopologicalSpace Γ'] [T2Space Γ']
    (π : P →ₜ* Γ) (G : OpenSubgroup Γ) (a : G ≃ₜ* Γ')

local instance arithmeticPreimage_compactSpace : CompactSpace (arithmeticPreimage π G) :=
  (arithmeticPreimage π G).isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance hom_ker_compactSpace {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [T2Space B] (f : A →ₜ* B) :
    CompactSpace f.toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker f

local notation "ρ" => reparametrizedArithmetic π G a

/-- The mixed quotient of an arithmetic open preimage is the preimage in the
original mixed quotient, with the geometric residual subgroup retained. -/
def arithmeticRestrictionEquiv :
    ArithmeticQuotient sigma sigma' (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρ)) ≃ₜ*
      arithmeticPreimage (arithmeticProjection sigma sigma' π) G := by
  let H := arithmeticPreimage π G
  let K := (ρ).toMonoidHom.ker
  have hle : π.toMonoidHom.ker ≤ H.toSubgroup := by
    intro x hx
    change π x ∈ G
    rw [show π x = 1 from hx]
    exact G.one_mem
  have hK : K = π.toMonoidHom.ker.subgroupOf H.toSubgroup := by
    ext x
    change a (restrictedArithmetic π G x) = 1 ↔ π x.val = 1
    constructor
    · intro hx
      exact congrArg Subtype.val (a.injective (hx.trans a.map_one.symm))
    · intro hx
      exact (congrArg a (Subtype.ext hx)).trans a.map_one
  have hmap : (arithmeticKernel sigma sigma' K).map H.toSubgroup.subtype =
      arithmeticKernel sigma sigma' π.toMonoidHom.ker := by
    rw [hK]
    exact arithmeticKernel_subgroupOf_map sigma sigma' π.toMonoidHom.ker H.toSubgroup hle
  exact quotientPreimageEquiv π G (arithmeticKernel sigma sigma' π.toMonoidHom.ker)
    (arithmeticKernel_le sigma sigma' _) (arithmeticKernel_isClosed sigma sigma' _)
    (arithmeticKernel sigma sigma' K) hmap

/-- The comparison preserves the original labels on the constant preimage. -/
theorem arithmeticRestrictionEquiv_over_base
    (x : ArithmeticQuotient sigma sigma' (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρ))) :
    reparametrizedArithmetic (arithmeticProjection sigma sigma' π) G a
        (arithmeticRestrictionEquiv sigma sigma' π G a x) =
      arithmeticProjection sigma sigma' ρ x := by
  obtain ⟨g, rfl⟩ := arithmeticMk_surjective sigma sigma' (ρ).toMonoidHom.ker x
  rfl

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

section OneCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    (E : IntermediateField k κ) [IsSepClosure E κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {X : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
    (a : G ≃ₜ* Gal(κ/E)) (ha : ∀ (s : G) (z : κ), a s z = (s : Gal(κ/k)) z)

local notation "π" => arithmeticFundamentalGroupHom k κ f x
local notation "xE" => arithmeticConstantFieldLift k E κ f x
local notation "fE" => Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f
local notation "πE" => arithmeticFundamentalGroupHom E κ fE xE
local notation "α" => constantCoverGroupEquivArithmeticPreimage k κ E f x G hfix

include hfix ha in
/-- The actual constant cover inherits the corresponding two-prime-set
quotient and its original arithmetic marking over the constant field. -/
theorem exists_constantCover_twoPrimeSetEquiv_over_base (sigma sigma' : Set ℕ) :
    let : T2Space Gal(κ/E) := krullTopology_t2 (K := E) (L := κ)
    let : T1Space Gal(κ/E) :=
      @T2Space.t1Space Gal(κ/E) (krullTopology E κ)
        (krullTopology_t2 (K := E) (L := κ))
    let qE := πE
    let : CompactSpace qE.toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker qE
    ∃ b : TwoPrimeSet.ArithmeticQuotient sigma sigma' qE.toMonoidHom.ker ≃ₜ*
        arithmeticPreimage (TwoPrimeSet.arithmeticProjection sigma sigma' π) G,
      ∀ z, reparametrizedArithmetic (TwoPrimeSet.arithmeticProjection sigma sigma' π) G a (b z) =
        TwoPrimeSet.arithmeticProjection sigma sigma' qE z := by
  intro hT2 hT1 qE hCompact
  obtain ⟨c, _, hc⟩ := exists_constantCover_group_innerCorrection k κ E f x G hfix a ha
  let β := innerCorrectedGroupEquiv α c
  let ρ := reparametrizedArithmetic π G a
  let : CompactSpace (arithmeticPreimage π G) :=
    (arithmeticPreimage π G).isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let : CompactSpace ρ.toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker ρ
  let B := TwoPrimeSet.arithmeticCongr sigma sigma' qE ρ β hc
  let R := TwoPrimeSet.arithmeticRestrictionEquiv sigma sigma' π G a
  refine ⟨B.trans R, fun z => ?_⟩
  exact (TwoPrimeSet.arithmeticRestrictionEquiv_over_base sigma sigma' π G a (B z)).trans
    (TwoPrimeSet.arithmeticCongr_over_base sigma sigma' qE ρ β hc z)

end OneCurve

section TwoCurves

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ]
    (E : IntermediateField k κ) [IsSepClosure E κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {X₁ X₂ : Scheme.{u}} [ConnectedSpace X₁] [ConnectedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    [GeometricallyConnected f₁] [GeometricallyConnected f₂]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
    (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
    (a : G ≃ₜ* Gal(κ/E)) (ha : ∀ (s : G) (z : κ), a s z = (s : Gal(κ/k)) z)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ x₂
local notation "πE₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₁)
  (arithmeticConstantFieldLift k E κ f₁ x₁)
local notation "πE₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) f₂)
  (arithmeticConstantFieldLift k E κ f₂ x₂)

include hfix ha in
/-- A marked two-prime-set isomorphism restricts to the same actual finite
constant covers, preserving the specified field labels. -/
theorem exists_constantCover_markedTwoPrimeSetEquiv (sigma sigma' : Set ℕ) :
    let π₁₀ := π₁
    let π₂₀ := π₂
    let : T2Space Gal(κ/E) := krullTopology_t2 (K := E) (L := κ)
    let : T1Space Gal(κ/E) :=
      @T2Space.t1Space Gal(κ/E) (krullTopology E κ)
        (krullTopology_t2 (K := E) (L := κ))
    let π₁E := πE₁
    let π₂E := πE₂
    let : CompactSpace π₁E.toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker π₁E
    let : CompactSpace π₂E.toMonoidHom.ker := ContinuousMonoidHom.compactSpace_ker π₂E
    ∀ (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁₀.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂₀.toMonoidHom.ker)
      (_he : ∀ z, TwoPrimeSet.arithmeticProjection sigma sigma' π₂₀ (e z) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁₀ z),
      ∃ eE : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁E.toMonoidHom.ker ≃ₜ*
          TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂E.toMonoidHom.ker,
        ∀ z, TwoPrimeSet.arithmeticProjection sigma sigma' π₂E (eE z) =
          TwoPrimeSet.arithmeticProjection sigma sigma' π₁E z := by
  intro π₁₀ π₂₀ hT2 hT1 π₁E π₂E hCompact₁ hCompact₂ e he
  obtain ⟨B₁, h₁⟩ := exists_constantCover_twoPrimeSetEquiv_over_base
    k κ E f₁ x₁ G hfix a ha sigma sigma'
  obtain ⟨B₂, h₂⟩ := exists_constantCover_twoPrimeSetEquiv_over_base
    k κ E f₂ x₂ G hfix a ha sigma sigma'
  let R := arithmeticPreimageEquiv e he G
  let bound₂ := @ContinuousMulEquiv.symm _ _ (_) (_) (_) (_) B₂
  let image₂ := @ContinuousMulEquiv.trans _ _ (_) (_) (_) (_) _ (_) (_) R bound₂
  let T := @ContinuousMulEquiv.trans _ _ (_) (_) (_) (_) _ (_) (_) B₁ image₂
  refine ⟨T, ?_⟩
  intro z
  have hval : B₂ (T z) = R (B₁ z) :=
    @ContinuousMulEquiv.apply_symm_apply _ _ (_) (_) (_) (_) B₂ (R (B₁ z))
  have hSource := h₁ z
  have hTarget := h₂ (T z)
  have hR := arithmeticPreimageEquiv_reparametrizedArithmetic e he G a (B₁ z)
  rw [hval] at hTarget
  exact hTarget.symm.trans (hR.trans hSource)

end TwoCurves

end AnabelianGeometry.ArithmeticIsomorphisms
