module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverSections
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetCoverPrimary

/-! # Primary geometric abelianizations of matched arithmetic covers -/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass
open scoped IsMulCommutative

universe u v

section OneCover

variable (sigma sigma' : Set ℕ)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))
  (H : Subgroup (arithmeticAbelianProjection sigma sigma' π).toMonoidHom.ker)

local notation "D" => π.toMonoidHom.ker
local notation "E" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticProjection sigma sigma' π))
local notation "A" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticAbelianProjection sigma sigma' π))
local notation "m" => geometricKernelMap sigma sigma' π

/-- The geometric intersection of the actual intermediate mixed arithmetic subgroup. -/
def abelianFirstIntermediateMixedGeometric : OpenSubgroup E :=
  (abelianFirstIntermediateMixed sigma sigma' π U H).comap
    (Subgroup.subtype E) continuous_subtype_val

/-- The geometric intersection of the actual original arithmetic subgroup. -/
def abelianFirstIntermediateOriginalGeometric : OpenSubgroup D :=
  (abelianFirstIntermediateOriginal sigma sigma' π U H).comap
    (Subgroup.subtype D) continuous_subtype_val

local notation "C" => OpenSubgroup.toSubgroup
  (abelianFirstIntermediateMixedGeometric sigma sigma' π U H)
local notation "B" => OpenSubgroup.toSubgroup
  (abelianFirstIntermediateOriginalGeometric sigma sigma' π U H)

/-- The original mixed quotient restricts to the actual geometric subgroups of the covers. -/
def abelianFirstIntermediateGeometricMap : B →ₜ* C :=
  ContinuousMonoidHom.restrictPreimage m C

/-- On geometric cover representatives the restricted map is the original quotient map. -/
@[simp] theorem abelianFirstIntermediateGeometricMap_val (b : B) :
    (abelianFirstIntermediateGeometricMap sigma sigma' π U H b).val = m b.val := rfl

/-- The geometric map of the cover surjects onto its actual mixed geometric subgroup. -/
theorem abelianFirstIntermediateGeometricMap_surjective :
    Function.Surjective (abelianFirstIntermediateGeometricMap sigma sigma' π U H) :=
  ContinuousMonoidHom.restrictPreimage_surjective m
    (geometricKernelMap_surjective sigma sigma' π) C

local instance originalCoverGeometric_compact : CompactSpace B :=
  ((abelianFirstIntermediateOriginalGeometric sigma sigma' π U H).isClosed
    ).isClosedEmbedding_subtypeVal.compactSpace

local instance mixedGeometric_compact : CompactSpace E :=
  Function.Surjective.compactSpace (geometricKernelMap sigma sigma' π).continuous_toFun
    (geometricKernelMap_surjective sigma sigma' π)

local instance mixedCoverGeometric_compact : CompactSpace C :=
  ((abelianFirstIntermediateMixedGeometric sigma sigma' π U H).isClosed
    ).isClosedEmbedding_subtypeVal.compactSpace

/-- An arithmetic cover element acts on the geometric intersection by conjugation. -/
theorem abelianFirstIntermediateOriginalGeometric_normalizes (g : P)
    (hg : g ∈ abelianFirstIntermediateOriginal sigma sigma' π U H) (b : B) :
    Subgroup.conjNormalContinuousMulEquiv D g b.val ∈ B := by
  let W := abelianFirstIntermediateOriginal sigma sigma' π U H
  change g * b.val.val * g⁻¹ ∈ W
  exact W.mul_mem (W.mul_mem hg b.property) (W.inv_mem hg)

variable [TotallyDisconnectedSpace P]
  (hH : (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U :
    Subgroup (arithmeticAbelianProjection sigma sigma' π).toMonoidHom.ker) ≤ H)

include hH in
/-- The geometric subgroup of the original intermediate arithmetic cover is normal in the
original geometric kernel. -/
theorem intermediateOriginalGeometric_normal : Subgroup.Normal B := by
  let : IsMulCommutative A :=
    arithmeticFirstProjection_ker_isMulCommutative (arithmeticProjection sigma sigma' π)
  change Subgroup.Normal ((abelianFirstIntermediateOriginal sigma sigma' π U H : Subgroup P).comap
    (Subgroup.subtype D))
  rw [abelianFirstIntermediateOriginal_geometric sigma sigma' π U H hH]
  infer_instance

include hH in
/-- The original intermediate geometric quotient is commutative and has an open normal basis
in `sigmaGroup sigma'`. -/
theorem intermediateOriginalGeometric_deck [Subgroup.Normal B] :
    IsMulCommutative (D ⧸ B) ∧ HasOpenNormalBasisInClass (sigmaGroup sigma') (D ⧸ B) := by
  let : IsMulCommutative A :=
    arithmeticFirstProjection_ker_isMulCommutative (arithmeticProjection sigma sigma' π)
  let T : OpenNormalSubgroup A :=
    ⟨⟨H, Subgroup.isOpen_mono hH
      (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U).isOpen'⟩,
      inferInstance⟩
  let f := (OpenNormalSubgroup.quotientProj T).comp (abelianFirstGeometricMap sigma sigma' π)
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective (T : Subgroup A)).comp
      (abelianFirstGeometricMap_surjective sigma sigma' π)
  have hk : f.toMonoidHom.ker = B := by
    change f.toMonoidHom.ker = (abelianFirstIntermediateOriginal sigma sigma' π U H :
      Subgroup P).comap (Subgroup.subtype D)
    rw [abelianFirstIntermediateOriginal_geometric sigma sigma' π U H hH]
    ext d
    change QuotientGroup.mk' (T : Subgroup A) (abelianFirstGeometricMap sigma sigma' π d) = 1 ↔
      abelianFirstGeometricMap sigma sigma' π d ∈ (T : Subgroup A)
    exact QuotientGroup.eq_one_iff (abelianFirstGeometricMap sigma sigma' π d)
  let : CompactSpace A := Function.Surjective.compactSpace
    (abelianFirstGeometricMap sigma sigma' π).continuous_toFun
    (abelianFirstGeometricMap_surjective sigma sigma' π)
  let : DiscreteTopology (A ⧸ (T : Subgroup A)) := OpenNormalSubgroup.quotientDiscrete T
  obtain ⟨e, _, _⟩ := QuotientGroup.existsUnique_quotientContinuousMulEquiv_of_surjective f B hf hk
  constructor
  · apply IsMulCommutative.of_comm
    intro x y
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (T : Subgroup A) (e x)
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (T : Subgroup A) (e y)
    apply e.injective
    rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, ← map_mul, mul_comm a b]
  · apply HasOpenNormalBasisInClass.ofContinuousMulEquiv _ e.symm
    apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
    intro V
    apply (sigmaGroup_formation sigma').quotientClosed
    exact HasOpenNormalBasisInClass.quotient_mem (sigmaGroup_formation sigma')
      ((AbelianProSigmaQuotient.hasOpenNormalBasisInClass sigma' D).ofContinuousMulEquiv
        (arithmeticAbelianGeometricEquiv sigma sigma' π)) T

variable (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)

include hH hsub hp in
/-- The primary abelianization of the original geometric cover survives in the mixed group. -/
def abelianFirstIntermediatePrimaryEquiv :
    AbelianProPQuotient p B ≃ₜ* AbelianProPQuotient p C := by
  let hB : Subgroup.Normal B := intermediateOriginalGeometric_normal sigma sigma' π U H hH
  let : Subgroup.Normal B := hB
  let : Subgroup.Normal (Subgroup.comap (ContinuousMonoidHom.toMonoidHom m) C) := hB
  have hdeck := intermediateOriginalGeometric_deck sigma sigma' π U H hH
  let : IsMulCommutative (D ⧸ Subgroup.comap (ContinuousMonoidHom.toMonoidHom m) C) := hdeck.1
  exact coverGeometricPrimaryEquiv m (abelianFirstIntermediateMixedGeometric sigma sigma' π U H)
    sigma sigma' hsub p hp (geometricKernelMap_surjective sigma sigma' π)
    (geometricKernelMap_ker sigma sigma' π) hdeck.2

/-- The primary comparison uses the original quotient map on geometric cover representatives. -/
theorem abelianFirstIntermediatePrimaryEquiv_apply_mk (b : B) :
    abelianFirstIntermediatePrimaryEquiv sigma sigma' π U H hH hsub p hp
        (AbelianProPQuotient.mk p B b) =
      AbelianProPQuotient.mk p C (abelianFirstIntermediateGeometricMap sigma sigma' π U H b) := rfl

end OneCover

/-- An ambient conjugation restricts to a geometric subgroup it preserves. -/
def coverGeometricConjugation
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (D : Subgroup P) [D.Normal] (B : Subgroup D) (g : P)
    (hg : ∀ b : B, Subgroup.conjNormalContinuousMulEquiv D g b.val ∈ B) : B →ₜ* B := by
  let f := (ContinuousMonoidHom.toContinuousMonoidHom
    (Subgroup.conjNormalContinuousMulEquiv D g)).comp (ContinuousMonoidHom.subtype B)
  exact
    { toMonoidHom := f.toMonoidHom.codRestrict B hg
      continuous_toFun := f.continuous_toFun.subtype_mk hg }

section MarkedCovers

variable (sigma sigma' : Set ℕ)
  {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))
  (H : Subgroup (arithmeticAbelianProjection sigma sigma' π).toMonoidHom.ker)

/-- The corresponding geometric subgroup of the first arithmetic kernel. -/
def abelianFirstIntermediateSubgroupOfMarked :
    Subgroup (arithmeticAbelianProjection sigma sigma' π').toMonoidHom.ker :=
  H.map (abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he).toMonoidHom

local notation "V" => abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U
local notation "J" => abelianFirstIntermediateSubgroupOfMarked sigma sigma' π π' e he H
local notation "C₁" => OpenSubgroup.toSubgroup
  (abelianFirstIntermediateMixedGeometric sigma sigma' π U H)
local notation "B₁" => OpenSubgroup.toSubgroup
  (abelianFirstIntermediateOriginalGeometric sigma sigma' π U H)
local notation "C₂" => OpenSubgroup.toSubgroup
  (abelianFirstIntermediateMixedGeometric sigma sigma' π'
    (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U)
    (abelianFirstIntermediateSubgroupOfMarked sigma sigma' π π' e he H))
local notation "B₂" => OpenSubgroup.toSubgroup
  (abelianFirstIntermediateOriginalGeometric sigma sigma' π'
    (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U)
    (abelianFirstIntermediateSubgroupOfMarked sigma sigma' π π' e he H))
local notation "q₁" => arithmeticMk sigma sigma' π.toMonoidHom.ker
local notation "q₂" => arithmeticMk sigma sigma' π'.toMonoidHom.ker

/-- The mixed arithmetic comparison restricts to the actual geometric cover subgroups. -/
def abelianFirstIntermediateMixedGeometricEquivOfMarked : C₁ ≃ₜ* C₂ := by
  let k := kernelContinuousMulEquiv e (arithmeticProjection sigma sigma' π).toMonoidHom
    (arithmeticProjection sigma sigma' π').toMonoidHom he
  have h (a : (arithmeticProjection sigma sigma' π).toMonoidHom.ker) :
      k a ∈ C₂ ↔ a ∈ C₁ := by
    change e a.val ∈ (abelianFirstIntermediateMixed sigma sigma' π' V
      (H.map (ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.toContinuousMonoidHom
        (abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he)))) : Subgroup _) ↔
      a.val ∈ (abelianFirstIntermediateMixed sigma sigma' π U H : Subgroup _)
    rw [← abelianFirstIntermediateMixed_map sigma sigma' π π' e he U H]
    constructor
    · rintro ⟨b, hb, hab⟩
      have hba : b = a.val := e.injective hab
      exact hba ▸ hb
    · intro ha
      exact ⟨a.val, ha, rfl⟩
  have hinv (b : C₂) : k.symm b.val ∈ C₁ := by
    apply (h (k.symm b.val)).mp
    rw [k.apply_symm_apply]
    exact b.property
  exact
    { toMulEquiv :=
        { toFun := fun a => ⟨k a.val, (h a.val).mpr a.property⟩
          invFun := fun b => ⟨k.symm b.val, hinv b⟩
          left_inv := fun a => Subtype.ext (k.symm_apply_apply a.val)
          right_inv := fun b => Subtype.ext (k.apply_symm_apply b.val)
          map_mul' := fun a b => Subtype.ext (map_mul k a.val b.val) }
      continuous_toFun := (k.continuous_toFun.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (k.continuous_invFun.comp continuous_subtype_val).subtype_mk _ }

/-- On mixed geometric representatives, the restricted equivalence is the given arithmetic map. -/
@[simp] theorem abelianFirstIntermediateMixedGeometricEquivOfMarked_val (a : C₁) :
    (abelianFirstIntermediateMixedGeometricEquivOfMarked sigma sigma' π π' e he U H a).val.val =
      e a.val.val := rfl

variable
  (hH : (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U :
    Subgroup (arithmeticAbelianProjection sigma sigma' π).toMonoidHom.ker) ≤ H)

include hH in
/-- Transport preserves the containment of the open geometric section. -/
theorem abelianFirstIntermediateSubgroupOfMarked_le :
    (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π') V :
      Subgroup (arithmeticAbelianProjection sigma sigma' π').toMonoidHom.ker) ≤ J := by
  rw [← abelianFirstCoverSectionOfMarked_geometric sigma sigma' π π' e he U]
  exact Subgroup.map_mono hH

variable [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']
  (hsub : sigma ⊆ sigma') (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma)

local instance matchedSourceOriginalCover_compact : CompactSpace B₁ :=
  ((abelianFirstIntermediateOriginalGeometric sigma sigma' π U H).isClosed
    ).isClosedEmbedding_subtypeVal.compactSpace

local instance matchedTargetOriginalCover_compact : CompactSpace B₂ :=
  ((abelianFirstIntermediateOriginalGeometric sigma sigma' π' V J).isClosed
    ).isClosedEmbedding_subtypeVal.compactSpace

local instance matchedSourceMixedCover_compact : CompactSpace C₁ :=
  Function.Surjective.compactSpace
    (abelianFirstIntermediateGeometricMap sigma sigma' π U H).continuous_toFun
    (abelianFirstIntermediateGeometricMap_surjective sigma sigma' π U H)

local instance matchedSourceMixedCover_totallyDisconnected : TotallyDisconnectedSpace C₁ := by
  let : TotallyDisconnectedSpace (arithmeticProjection sigma sigma' π).toMonoidHom.ker :=
    (geometricKernelEquiv sigma sigma' π).toHomeomorph.totallyDisconnectedSpace
  infer_instance

include hH hsub hp in
/-- The matched arithmetic isomorphism compares the original primary geometric cover groups. -/
def abelianFirstIntermediatePrimaryEquivOfMarked :
    AbelianProPQuotient p B₁ ≃ₜ* AbelianProPQuotient p B₂ :=
  (abelianFirstIntermediatePrimaryEquiv sigma sigma' π U H hH hsub p hp).trans
    ((primaryCongr p (abelianFirstIntermediateMixedGeometricEquivOfMarked
      sigma sigma' π π' e he U H)).trans
      (abelianFirstIntermediatePrimaryEquiv sigma sigma' π' V J
        (abelianFirstIntermediateSubgroupOfMarked_le sigma sigma' π π' e he U H hH)
        hsub p hp).symm)

/-- The comparison on original cover representatives is the marked map in the mixed group. -/
theorem abelianFirstIntermediatePrimaryEquivOfMarked_apply_mk (a : B₁) :
    abelianFirstIntermediatePrimaryEquiv sigma sigma' π' V J
        (abelianFirstIntermediateSubgroupOfMarked_le sigma sigma' π π' e he U H hH) hsub p hp
        (abelianFirstIntermediatePrimaryEquivOfMarked sigma sigma' π π' e he U H hH hsub p hp
          (AbelianProPQuotient.mk p B₁ a)) =
      AbelianProPQuotient.mk p C₂
        (abelianFirstIntermediateMixedGeometricEquivOfMarked sigma sigma' π π' e he U H
          (abelianFirstIntermediateGeometricMap sigma sigma' π U H a)) := by
  let c₁ := abelianFirstIntermediatePrimaryEquiv sigma sigma' π U H hH hsub p hp
  let c₂ := abelianFirstIntermediatePrimaryEquiv sigma sigma' π' V J
    (abelianFirstIntermediateSubgroupOfMarked_le sigma sigma' π π' e he U H hH) hsub p hp
  let k := abelianFirstIntermediateMixedGeometricEquivOfMarked sigma sigma' π π' e he U H
  change c₂ (c₂.symm (primaryCongr p k (c₁ (AbelianProPQuotient.mk p B₁ a)))) = _
  rw [c₂.apply_symm_apply, abelianFirstIntermediatePrimaryEquiv_apply_mk, primaryCongr_apply_mk]

/-- The paired primary comparison intertwines conjugation by corresponding lifts that
preserve the original geometric cover subgroups. -/
theorem abelianFirstIntermediatePrimaryEquivOfMarked_conjugation
    (g : P) (g' : P') (hmark : e (q₁ g) = q₂ g')
    (hg : ∀ b : B₁, Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g b.val ∈ B₁)
    (hg' : ∀ b : B₂, Subgroup.conjNormalContinuousMulEquiv π'.toMonoidHom.ker g' b.val ∈ B₂)
    (a : AbelianProPQuotient p B₁) :
    abelianFirstIntermediatePrimaryEquivOfMarked sigma sigma' π π' e he U H hH hsub p hp
      (AbelianProPQuotient.map p (coverGeometricConjugation π.toMonoidHom.ker B₁ g hg) a) =
    AbelianProPQuotient.map p (coverGeometricConjugation π'.toMonoidHom.ker B₂ g' hg')
      (abelianFirstIntermediatePrimaryEquivOfMarked sigma sigma' π π' e he U H hH hsub p hp a) := by
  let c := abelianFirstIntermediatePrimaryEquivOfMarked sigma sigma' π π' e he U H hH hsub p hp
  let c₂ := abelianFirstIntermediatePrimaryEquiv sigma sigma' π' V J
    (abelianFirstIntermediateSubgroupOfMarked_le sigma sigma' π π' e he U H hH) hsub p hp
  let m₁ := abelianFirstIntermediateGeometricMap sigma sigma' π U H
  let m₂ := abelianFirstIntermediateGeometricMap sigma sigma' π' V J
  let k := abelianFirstIntermediateMixedGeometricEquivOfMarked sigma sigma' π π' e he U H
  let s₁ := coverGeometricConjugation π.toMonoidHom.ker B₁ g hg
  let s₂ := coverGeometricConjugation π'.toMonoidHom.ker B₂ g' hg'
  have hc (x : B₁) : c₂ (c (AbelianProPQuotient.mk p B₁ x)) =
      AbelianProPQuotient.mk p C₂ (k (m₁ x)) :=
    abelianFirstIntermediatePrimaryEquivOfMarked_apply_mk
      sigma sigma' π π' e he U H hH hsub p hp x
  have hc₂ (x : B₂) : c₂ (AbelianProPQuotient.mk p B₂ x) =
      AbelianProPQuotient.mk p C₂ (m₂ x) :=
    abelianFirstIntermediatePrimaryEquiv_apply_mk sigma sigma' π' V J
      (abelianFirstIntermediateSubgroupOfMarked_le sigma sigma' π π' e he U H hH) hsub p hp x
  obtain ⟨b, rfl⟩ := AbelianProPQuotient.surjective_mk p B₁ a
  obtain ⟨b', hb'⟩ := abelianFirstIntermediateGeometricMap_surjective
    sigma sigma' π' V J (k (m₁ b))
  have hb : c (AbelianProPQuotient.mk p B₁ b) = AbelianProPQuotient.mk p B₂ b' := by
    apply c₂.injective
    rw [hc, hc₂]
    exact congrArg (AbelianProPQuotient.mk p C₂) hb'.symm
  change c (AbelianProPQuotient.map p s₁ (AbelianProPQuotient.mk p B₁ b)) =
    AbelianProPQuotient.map p s₂ (c (AbelianProPQuotient.mk p B₁ b))
  rw [hb, AbelianProPQuotient.map_apply_mk, AbelianProPQuotient.map_apply_mk]
  apply c₂.injective
  rw [hc, hc₂]
  apply congrArg (AbelianProPQuotient.mk p C₂)
  apply Subtype.ext
  apply Subtype.ext
  have hrep : q₂ b'.val.val = e (q₁ b.val.val) := congrArg (fun x : C₂ => x.val.val) hb'
  change e (q₁ (g * b.val.val * g⁻¹)) = q₂ (g' * b'.val.val * g'⁻¹)
  simp only [map_mul, map_inv, hrep, hmark]

/-- In particular the action of corresponding original arithmetic cover elements is preserved. -/
theorem abelianFirstIntermediatePrimaryEquivOfMarked_cover_conjugation
    (g : P) (g' : P') (hmark : e (q₁ g) = q₂ g')
    (hg : g ∈ abelianFirstIntermediateOriginal sigma sigma' π U H)
    (hg' : g' ∈ abelianFirstIntermediateOriginal sigma sigma' π' V J)
    (a : AbelianProPQuotient p B₁) :
    abelianFirstIntermediatePrimaryEquivOfMarked sigma sigma' π π' e he U H hH hsub p hp
      (AbelianProPQuotient.map p (coverGeometricConjugation π.toMonoidHom.ker B₁ g
        (abelianFirstIntermediateOriginalGeometric_normalizes sigma sigma' π U H g hg)) a) =
    AbelianProPQuotient.map p (coverGeometricConjugation π'.toMonoidHom.ker B₂ g'
      (abelianFirstIntermediateOriginalGeometric_normalizes sigma sigma' π' V J g' hg'))
      (abelianFirstIntermediatePrimaryEquivOfMarked sigma sigma' π π' e he U H hH hsub p hp a) :=
  abelianFirstIntermediatePrimaryEquivOfMarked_conjugation sigma sigma' π π' e he U H hH hsub p hp
    g g' hmark (abelianFirstIntermediateOriginalGeometric_normalizes sigma sigma' π U H g hg)
    (abelianFirstIntermediateOriginalGeometric_normalizes sigma sigma' π' V J g' hg') a

end MarkedCovers

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
