module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetTopCoverPrimary

/-! # Marked arithmetic and geometric lifts on the actual top covers -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

universe u v

section DeckProjection

variable (sigma sigma' : Set ℕ) {P : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))

/-- The geometric representative maps to its class in the actual first-layer deck group. -/
def abelianFirstTopDeckClass : π.toMonoidHom.ker →ₜ* AbelianFirstOpenDeck sigma sigma' π U :=
  (OpenNormalSubgroup.quotientProj
    (geometricCoverOpenNormal (arithmeticAbelianProjection sigma sigma' π) U)).comp
      (abelianFirstGeometricMap sigma sigma' π)

/-- The first-layer deck class is the image of the class in the original geometric quotient. -/
theorem abelianFirstTopDeckClass_original (d : π.toMonoidHom.ker) :
    abelianFirstTopDeckClass sigma sigma' π U d =
      abelianFirstOpenDeckOriginalEquiv sigma sigma' π U
        (OpenNormalSubgroup.quotientProj (abelianFirstOpenDeckOriginalKernel sigma sigma' π U) d) :=
  rfl

end DeckProjection

section MatchedLifts

variable (sigma sigma' : Set ℕ) {P P' : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P'] [T2Space P']
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (π' : P' →ₜ* Γ)
  [CompactSpace π.toMonoidHom.ker] [CompactSpace π'.toMonoidHom.ker]
  (e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma sigma' π'.toMonoidHom.ker)
  (he : ∀ g, arithmeticProjection sigma sigma' π' (e g) = arithmeticProjection sigma sigma' π g)
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))

local notation "V" => abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U
local notation "q₁" => arithmeticMk sigma sigma' π.toMonoidHom.ker
local notation "q₂" => arithmeticMk sigma sigma' π'.toMonoidHom.ker
local notation "H₁" => abelianFirstTopCoverOriginal sigma sigma' π U
local notation "H₂" => abelianFirstTopCoverOriginal sigma sigma' π'
  (abelianFirstCoverSectionOfMarked sigma sigma' π π' e he U)

include he in
private theorem topCoverMarked_lift_label (g : P) (b : P') (hb : e (q₁ g) = q₂ b) :
    π' b = π g := by
  rw [← arithmeticProjection_apply_mk sigma sigma' π' b, ← hb, he,
    arithmeticProjection_apply_mk sigma sigma' π g]

/-- Each original arithmetic cover representative has a corresponding representative in
the matched original cover with the same arithmetic label. -/
theorem exists_topCoverMarked_arithmeticLift (g : P) (hg : g ∈ H₁) :
    ∃ b : P', b ∈ H₂ ∧ e (q₁ g) = q₂ b ∧ π' b = π g := by
  have hgq := (abelianFirstTopCoverOriginal_mem_iff sigma sigma' π U g).mp hg
  have heq : e (q₁ g) ∈ (abelianFirstTopCoverMixed sigma sigma' π' V : Subgroup _) := by
    rw [← abelianFirstTopCoverMixed_map_ofMarked sigma sigma' π π' e he U]
    exact ⟨q₁ g, hgq, rfl⟩
  rw [← abelianFirstTopCoverOriginal_map sigma sigma' π' V] at heq
  obtain ⟨b, hb, hq⟩ := heq
  exact ⟨b, hb, hq.symm, topCoverMarked_lift_label sigma sigma' π π' e he g b hq.symm⟩

variable [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace P']

/-- Corresponding original geometric representatives give corresponding first-layer deck classes. -/
theorem topCoverMarked_deckClass_eq (g : π.toMonoidHom.ker) (b : π'.toMonoidHom.ker)
    (hb : e (q₁ g.val) = q₂ b.val) :
    abelianFirstOpenDeckEquivOfMarked sigma sigma' π π' e he U
        (abelianFirstTopDeckClass sigma sigma' π U g) =
      abelianFirstTopDeckClass sigma sigma' π' V b := by
  have h : abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he
      (abelianFirstGeometricMap sigma sigma' π g) = abelianFirstGeometricMap sigma sigma' π' b := by
    apply Subtype.ext
    change arithmeticAbelianEquivOfMarked sigma sigma' π π' e he
      (abelianFirstGeometricMap sigma sigma' π g).val =
      (abelianFirstGeometricMap sigma sigma' π' b).val
    rw [abelianFirstGeometricMap_val, abelianFirstGeometricMap_val, arithmeticAbelianMk_apply,
      arithmeticAbelianMk_apply, arithmeticAbelianEquivOfMarked_apply_firstMk, hb]
  change QuotientGroup.mk' _ (abelianFirstGeometricEquivOfMarked sigma sigma' π π' e he
    (abelianFirstGeometricMap sigma sigma' π g)) =
      QuotientGroup.mk' _ (abelianFirstGeometricMap sigma sigma' π' b)
  rw [h]

/-- Each original geometric representative has a geometric partner with the matching
mixed class and the matching actual first-layer deck class. -/
theorem exists_topCoverMarked_geometricLift (g : π.toMonoidHom.ker) :
    ∃ b : π'.toMonoidHom.ker, e (q₁ g.val) = q₂ b.val ∧
      abelianFirstOpenDeckEquivOfMarked sigma sigma' π π' e he U
          (abelianFirstTopDeckClass sigma sigma' π U g) =
        abelianFirstTopDeckClass sigma sigma' π' V b := by
  obtain ⟨b, hb⟩ := arithmeticMk_surjective sigma sigma' π'.toMonoidHom.ker (e (q₁ g.val))
  have hlabel := topCoverMarked_lift_label sigma sigma' π π' e he g.val b hb.symm
  let b₀ : π'.toMonoidHom.ker := ⟨b, hlabel.trans g.property⟩
  exact ⟨b₀, hb.symm, topCoverMarked_deckClass_eq sigma sigma' π π' e he U g b₀ hb.symm⟩

end MatchedLifts

section TopCoverAction

variable (sigma sigma' : Set ℕ) {P : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (ArithmeticAbelianQuotient sigma sigma' π))
  (p : ℕ) [Fact p.Prime]

local notation "D" => π.toMonoidHom.ker
local notation "H" => abelianFirstTopCoverOriginal sigma sigma' π U
local notation "B" => abelianFirstTopCoverGeometric sigma sigma' π U
local notation "act" => abelianFirstTopCoverPrimaryAction sigma sigma' π U p
local notation "conj" => fun g => coverGeometricConjugation π.toMonoidHom.ker
  (abelianFirstTopCoverGeometric sigma sigma' π U) g
  (abelianFirstTopCoverGeometric_normalizes sigma sigma' π U g)

/-- The primary action is ambient conjugation on the original cover representatives. -/
@[simp] theorem abelianFirstTopCoverPrimaryAction_apply_mk (g : P) (b : B) :
    act g (AbelianProPQuotient.mk p B b) = AbelianProPQuotient.mk p B (conj g b) := rfl

/-- Successive conjugations on the top cover are conjugation by the product. -/
theorem abelianFirstTopCoverPrimaryAction_mul (g h : P) (a : AbelianProPQuotient p B) :
    act g (act h a) = act (g * h) a := by
  obtain ⟨b, rfl⟩ := AbelianProPQuotient.surjective_mk p B a
  simp only [abelianFirstTopCoverPrimaryAction_apply_mk]
  apply congrArg (AbelianProPQuotient.mk p B)
  apply Subtype.ext
  apply Subtype.ext
  change g * (h * b.val.val * h⁻¹) * g⁻¹ = (g * h) * b.val.val * (g * h)⁻¹
  group

/-- Two lifts with quotient in the geometric cover subgroup have the same primary action. -/
theorem abelianFirstTopCoverPrimaryAction_eq_of_mul_inv_mem (g h : P)
    (hhh : g * h⁻¹ ∈ (H : Subgroup P) ⊓ D) (a : AbelianProPQuotient p B) : act g a = act h a := by
  obtain ⟨b, rfl⟩ := AbelianProPQuotient.surjective_mk p B a
  let t : B := ⟨⟨g * h⁻¹, hhh.2⟩, hhh.1⟩
  have hb : conj g b = t * (conj h b) * t⁻¹ := by
    apply Subtype.ext
    apply Subtype.ext
    change g * b.val.val * g⁻¹ = (g * h⁻¹) * (h * b.val.val * h⁻¹) * (g * h⁻¹)⁻¹
    group
  rw [abelianFirstTopCoverPrimaryAction_apply_mk, abelianFirstTopCoverPrimaryAction_apply_mk, hb]
  rw [map_mul, map_mul, map_inv, mul_comm (AbelianProPQuotient.mk p B t), mul_inv_cancel_right]

/-- Arithmetic lifts in the top cover commute with the actions of geometric deck lifts. -/
theorem abelianFirstTopCoverPrimaryAction_commute (s : P) (hs : s ∈ H) (g : D)
    (a : AbelianProPQuotient p B) : act s (act g.val a) = act g.val (act s a) := by
  rw [abelianFirstTopCoverPrimaryAction_mul, abelianFirstTopCoverPrimaryAction_mul]
  apply abelianFirstTopCoverPrimaryAction_eq_of_mul_inv_mem
  rw [mul_inv_rev]
  constructor
  · rw [mul_assoc, ← mul_assoc g.val s⁻¹ g.val⁻¹]
    exact (H).mul_mem hs ((H).isNormal'.conj_mem s⁻¹ ((H).inv_mem hs) g.val)
  · have hh : s * g.val * s⁻¹ ∈ D := (inferInstance : Subgroup.Normal D).conj_mem
      g.val g.property s
    rw [← mul_assoc]
    exact (D).mul_mem hh ((D).inv_mem g.property)

variable [TotallyDisconnectedSpace P]

/-- The primary action of a geometric representative depends only on its actual deck class. -/
theorem abelianFirstTopCoverPrimaryAction_eq_of_deckClass (g h : D)
    (hgh : abelianFirstTopDeckClass sigma sigma' π U g =
      abelianFirstTopDeckClass sigma sigma' π U h)
    (a : AbelianProPQuotient p B) : act g.val a = act h.val a := by
  rw [abelianFirstTopDeckClass_original, abelianFirstTopDeckClass_original] at hgh
  let N : Subgroup D := abelianFirstOpenDeckOriginalKernel sigma sigma' π U
  let : N.Normal := (abelianFirstOpenDeckOriginalKernel sigma sigma' π U).isNormal'
  have hclass : QuotientGroup.mk' N g = QuotientGroup.mk' N h :=
    (abelianFirstOpenDeckOriginalEquiv sigma sigma' π U).injective hgh
  have hd := QuotientGroup.eq_iff_div_mem.mp hclass
  change g / h ∈ (abelianFirstOpenDeckOriginalKernel sigma sigma' π U : Subgroup D) at hd
  rw [div_eq_mul_inv, ← abelianFirstTopCoverOriginal_geometric sigma sigma' π U] at hd
  apply abelianFirstTopCoverPrimaryAction_eq_of_mul_inv_mem
  exact ⟨hd, (D).mul_mem g.property ((D).inv_mem h.property)⟩

end TopCoverAction

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
