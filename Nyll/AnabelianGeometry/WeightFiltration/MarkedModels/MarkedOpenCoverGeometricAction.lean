/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedOpenCoverArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TwoPrimeSetAbelianCoverPrimary

/-! # Geometric conjugation on corresponding open cover subgroups -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

namespace ProCGroups.Abelian

universe u v

section RestrictedConjugation

variable {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (D : Subgroup P) (E : Subgroup Q) [D.Normal] [E.Normal]
  (q : P →ₜ* Q) (d : D →ₜ* E) (hd : ∀ x : D, (d x).val = q x.val)
  (H : Subgroup E)

local notation "B" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom d) H
local notation "r" => ContinuousMonoidHom.restrictPreimage d H

include hd in
/-- Restricting a quotient to geometric cover subgroups commutes with the
ambient conjugation of actual representatives. -/
theorem coverGeometricConjugation_restrictPreimage
    (g : P)
    (hg : ∀ x : B, Subgroup.conjNormalContinuousMulEquiv D g x.val ∈ B)
    (hg' : ∀ x : H, Subgroup.conjNormalContinuousMulEquiv E (q g) x.val ∈ H)
    (x : B) :
    r (coverGeometricConjugation D B g hg x) =
      coverGeometricConjugation E H (q g) hg' (r x) := by
  apply Subtype.ext
  apply Subtype.ext
  change (d (Subgroup.conjNormalContinuousMulEquiv D g x.val)).val =
    q g * (d x.val).val * (q g)⁻¹
  rw [hd, hd]
  change q (g * x.val.val * g⁻¹) = q g * q x.val.val * (q g)⁻¹
  rw [map_mul, map_mul, map_inv]

end RestrictedConjugation


variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ)
  (e : P ≃ₜ* Q) (he : ∀ x, ρ (e x) = π x) (W : OpenSubgroup P)

local notation "V" => markedOpenCoverImage e W
local notation "D" => π.toMonoidHom.ker
local notation "E" => ρ.toMonoidHom.ker
local notation "B₀" => OpenSubgroup.comap (Subgroup.subtype D) continuous_subtypeVal W
local notation "C₀" => OpenSubgroup.comap (Subgroup.subtype E) continuous_subtypeVal V
local notation "B" => OpenSubgroup.toSubgroup B₀
local notation "C" => OpenSubgroup.toSubgroup C₀
local notation "q" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom π)
  (Subgroup.subtype (OpenSubgroup.toSubgroup W))
local notation "r" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom ρ)
  (Subgroup.subtype (OpenSubgroup.toSubgroup V))
local notation "i" => markedOpenCoverEquiv e W

/-- Geometry of the cover is its literal intersection with the marked
kernel, and the marked open isomorphism respects that intersection. -/
def markedOpenCoverGeometricEquiv : B ≃ₜ* C :=
  let a := arithmeticCoverKernelEquiv π.toMonoidHom q W.toSubgroup
    (ContinuousMulEquiv.refl _) (fun _ => Iff.rfl)
  let b := arithmeticCoverKernelEquiv ρ.toMonoidHom r (V).toSubgroup
    (ContinuousMulEquiv.refl _) (fun _ => Iff.rfl)
  a.symm.trans ((kernelContinuousMulEquiv i q r (fun x => he x.val)).trans b)

omit [IsTopologicalGroup P] [IsTopologicalGroup Q] in
/-- The intersection isomorphism uses the same marked representative. -/
theorem markedOpenCoverGeometricEquiv_val (x : B) :
    (markedOpenCoverGeometricEquiv π ρ e he W x).val.val = e x.val.val := rfl

local notation "eΔ" => kernelContinuousMulEquiv e
  (ContinuousMonoidHom.toMonoidHom π) (ContinuousMonoidHom.toMonoidHom ρ) he

omit [IsTopologicalGroup P] [IsTopologicalGroup Q] in
/-- The ambient comparison maps the original geometric cover intersection
onto its corresponding geometric subgroup. -/
theorem markedOpenCoverGeometric_map : (B).map (eΔ).toMonoidHom = C := by
  let f := markedOpenCoverGeometricEquiv π ρ e he W
  have hf (x : B) : (f x).val = eΔ x.val :=
    Subtype.ext (markedOpenCoverGeometricEquiv_val π ρ e he W x)
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (hf ⟨u, hu⟩) ▸ (f ⟨u, hu⟩).property
  · intro hx
    obtain ⟨u, hu⟩ := f.surjective (⟨x, hx⟩ : C)
    exact ⟨u.val, u.property, (hf u).symm.trans (congrArg Subtype.val hu)⟩

/-- The marked mixed quotient identifies the two geometric deck groups. -/
def markedOpenCoverDeckEquiv [Subgroup.Normal B] [Subgroup.Normal C] :
    (D ⧸ B) ≃ₜ* (E ⧸ C) :=
  QuotientGroup.congrₜ B C eΔ (markedOpenCoverGeometric_map π ρ e he W)

omit [IsTopologicalGroup P] [IsTopologicalGroup Q] in
/-- The induced deck map is the actual marked geometric representative map. -/
theorem markedOpenCoverDeckEquiv_apply_mk [Subgroup.Normal B] [Subgroup.Normal C] (d : D) :
    markedOpenCoverDeckEquiv π ρ e he W (QuotientGroup.mk' B d) =
      QuotientGroup.mk' C (eΔ d) := rfl

variable [T2Space P] [T2Space Q] [TotallyDisconnectedSpace P]
  [CompactSpace π.toMonoidHom.ker] [CompactSpace ρ.toMonoidHom.ker]
  (p : ℕ) [Fact p.Prime]

local instance markedOpenCoverGeometric_compact : CompactSpace B :=
  (B₀).isClosed.isClosedEmbedding_subtypeVal.compactSpace

local instance markedOpenCoverImageGeometric_compact : CompactSpace C :=
  (C₀).isClosed.isClosedEmbedding_subtypeVal.compactSpace

/-- Whenever ambient representatives preserve the two cover intersections,
the marked primary comparison intertwines the actual conjugation maps. -/
theorem markedOpenCoverGeometricEquiv_primaryConjugation
    (g : P) (w : Q) (hw : e g = w)
    (hg : ∀ x : B, Subgroup.conjNormalContinuousMulEquiv D g x.val ∈ B)
    (hw' : ∀ x : C, Subgroup.conjNormalContinuousMulEquiv E w x.val ∈ C)
    (x : AbelianProPQuotient p B) :
    let F := primaryCongr p (markedOpenCoverGeometricEquiv π ρ e he W)
    F (AbelianProPQuotient.map p (coverGeometricConjugation D B g hg) x) =
      AbelianProPQuotient.map p (coverGeometricConjugation E C w hw') (F x) := by
  dsimp only
  obtain ⟨x, rfl⟩ := AbelianProPQuotient.surjective_mk p B x
  rw [AbelianProPQuotient.map_apply_mk, primaryCongr_apply_mk, primaryCongr_apply_mk,
    AbelianProPQuotient.map_apply_mk]
  apply congrArg (AbelianProPQuotient.mk p C)
  apply Subtype.ext
  apply Subtype.ext
  change e (g * x.val.val * g⁻¹) = w * e x.val.val * w⁻¹
  simp only [map_mul, map_inv, hw]

end ProCGroups.Abelian
