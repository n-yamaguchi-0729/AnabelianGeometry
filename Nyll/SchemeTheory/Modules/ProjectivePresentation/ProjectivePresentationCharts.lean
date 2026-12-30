/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationIso
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.PullbackFrame
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! # Frame opens and inverse image of projective presentations -/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_span_X)

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (R : Type u) [CommRing R] (N : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

/-- On a standard open the ratio cuts out exactly the overlap. -/
theorem AlgebraicGeometry.ProjSpace.ratioOpen (i j : Fin (N + 1)) :
    (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N i j)) =
      Proj.basicOpen 𝒜 (MvPolynomial.X i) ⊓ Proj.basicOpen 𝒜 (MvPolynomial.X j) := by
  let D := Proj.basicOpen 𝒜 (MvPolynomial.X i)
  let E := Proj.basicOpen 𝒜 (MvPolynomial.X j)
  let z := Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N i j)
  let e := Proj.basicOpenIsoSpec 𝒜 _ (X_mem_one R N i) one_pos
  have fraction : Away.isLocalizationElem (X_mem_one R N i)
      (X_mem_one R N j) = ProjSpace.ratio R N i j := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.isLocalizationElem, Away.val_mk, ProjSpace.ratio, pow_one]
  have chart : D.ι ⁻¹ᵁ E = D.ι ⁻¹ᵁ (Proj 𝒜).basicOpen z := by
    have fac : D.ι = e.hom ≫ Proj.awayι 𝒜 _ (X_mem_one R N i) one_pos := by
      rw [← Proj.basicOpenIsoSpec_inv_ι]
      exact (e.hom_inv_id_assoc D.ι).symm
    conv_lhs => rw [fac, Scheme.Hom.comp_preimage]
    unfold E
    rw [Proj.awayι_preimage_basicOpen 𝒜 _ _ (X_mem_one R N j) one_pos, fraction,
      ← Scheme.Opens.toSpecΓ_preimage_basicOpen]
    unfold e
    erw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec, Scheme.Hom.comp_preimage,
      SpecMap_preimage_basicOpen]
  have eq := congrArg (fun U => D.ι ''ᵁ U) chart
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at eq
  have bound : (Proj 𝒜).basicOpen z ≤ D := (Proj 𝒜).basicOpen_le z
  rw [inf_eq_right.mpr bound] at eq
  exact eq.symm

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_ProjPresentation_mem_preimage_basicOpen_iff
namespace AlgebraicGeometry.Scheme.Modules.PresChart

lemma isUnit_germ_ratio_iff (i j : Fin (N + 1)) (y : Proj 𝒜)
    (hy : y ∈ Proj.basicOpen 𝒜 (MvPolynomial.X j)) :
    IsUnit ((Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 (MvPolynomial.X j)) y hy
      (Proj.awayToSection 𝒜 (MvPolynomial.X j) (ProjSpace.ratio R N j i))) ↔
      y ∈ Proj.basicOpen 𝒜 (MvPolynomial.X i) := by
  rw [← Scheme.mem_basicOpen _ _ y hy, ProjSpace.ratioOpen, Opens.mem_inf]
  exact and_iff_right hy

end AlgebraicGeometry.Scheme.Modules.PresChart
end Scheme_Modules_ProjPresentation_mem_preimage_basicOpen_iff
end AlgebraicCurves.Geometry.Sheaves.Proofs

end

namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules} {N : ℕ}
    {f : X ⟶ Spec (.of R)} (d : M.ProjPresentation f N)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

/-- Inverse image of the standard projective chart indexed by the chosen section. -/
noncomputable abbrev chartOpen (i : Fin (N + 1)) : X.Opens :=
  d.toProj ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)

theorem restrict_ratio {D W : X.Opens} (k : W ≤ D) (z : Γ(X, D)) (s t : Γ(M, ⊤))
    (eq : z • M.presheaf.map (homOfLE le_top).op s =
      M.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op t) :
    X.presheaf.map (homOfLE k).op z • M.presheaf.map (homOfLE le_top).op s =
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t := by
  have r := congrArg (M.presheaf.map (homOfLE k).op) eq
  rw [M.map_smul] at r
  have restrict (v : Γ(M, ⊤)) :
      M.presheaf.map (homOfLE k).op (M.presheaf.map (homOfLE le_top).op v) =
        M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op v :=
    (PresheafOfModules.map_comp_apply M.val (homOfLE (le_top : D ≤ ⊤)).op (homOfLE k).op v).symm
  rw [restrict, restrict] at r
  exact r

/-- The chart is maximal among opens with the indicated frame. -/
theorem le_chartOpen {i : Fin (N + 1)} {V : X.Opens} (h : IsFrameOn (d.σ i) V) :
    V ≤ d.chartOpen i := by
  intro x hx
  have cover := Proj.iSup_basicOpen_eq_top 𝒜 MvPolynomial.X (irrelevant_le_span_X R N)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (cover.ge (show d.toProj x ∈ ⊤ from trivial))
  let W := V ⊓ d.chartOpen j
  have k : W ≤ d.chartOpen j := inf_le_right
  let z := d.toProj.app (Proj.basicOpen 𝒜 (MvPolynomial.X j))
    (Proj.awayToSection 𝒜 _ (ProjSpace.ratio R N j i))
  have frame := (d.framing j).mono k
  obtain ⟨a, ha, eq⟩ := frame.exists_isUnit_smul_eq (h.mono inf_le_left)
    (W := W) le_top le_rfl
  have same : X.presheaf.map (homOfLE k).op z = a := by
    apply (frame.bijective (W := W) le_top le_rfl).1
    exact (restrict_ratio k z (d.σ j) (d.σ i) (d.app_ratio_smul j i)).trans eq.symm
  have locus : W ⊓ X.basicOpen z = W := by
    rw [← Scheme.basicOpen_res _ z (homOfLE k).op, same, X.basicOpen_of_isUnit ha]
  have member : x ∈ X.basicOpen z := (locus.ge (show x ∈ W from ⟨hx, hj⟩)).2
  unfold z at member
  rw [← Scheme.preimage_basicOpen, ProjSpace.ratioOpen, Scheme.Hom.preimage_inf] at member
  exact member.2

/-- Pull a presentation back by composing its projective map with the base morphism. -/
noncomputable def pullAlong {Y : Scheme.{u}} (p : Y ⟶ X) :
    ((Modules.pullback p).obj M).ProjPresentation (p ≫ f) N where
  σ i := pullbackLocalSection p (d.σ i)
  toProj := p ≫ d.toProj
  toProj_π := (Category.assoc _ _ _).trans (congrArg (p ≫ ·) d.toProj_π)
  frame i V k := bijective_smul_unit_app_of_bijective_smul p M (d.σ i)
    (V := d.chartOpen i) (d.frame i) V k
  app_ratio_smul i j := by
    have eq := congrArg (pullbackLocalSection p (L := M) (U := d.chartOpen i))
      (d.app_ratio_smul i j)
    rw [pullbackLocalSection_smul, ← map_homOfLE_pullbackLocalSection,
      ← map_homOfLE_pullbackLocalSection] at eq
    rw [Scheme.Hom.comp_app]
    exact eq

end

theorem chartOpen_cover {S : Type u} [CommRing S] {X : Scheme.{u}}
    {L : X.Modules} {f : X ⟶ Spec (.of S)} {N : ℕ} (d : L.ProjPresentation f N) :
    iSup d.chartOpen = ⊤ := by
  unfold ProjPresentation.chartOpen
  rw [← Scheme.Hom.preimage_iSup, Proj.iSup_basicOpen_eq_top _ _
    (irrelevant_le_span_X S N), Scheme.Hom.preimage_top]

theorem mem_preimage_basicOpen_iff
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {M : X.Modules} {N : ℕ}
    (𝔓 : M.ProjPresentation f N) (i : Fin (N + 1)) (x : X) :
    x ∈ 𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X i) ↔
      ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
        Function.Bijective fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
          (𝔓.σ i) : Γ(M, V)) :=
  ⟨fun hx => ⟨_, hx, 𝔓.frame i⟩, fun ⟨U, hx, h⟩ =>
    𝔓.le_chartOpen (i := i) (V := U) (fun W _ k => h W k) hx⟩

theorem exists_projPresentation_pullback_sigma_eq_toProj_eq
    {R : Type u} [CommRing R] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of R)} (p : X' ⟶ X)
    {M : X.Modules} {N : ℕ} (𝔓 : M.ProjPresentation f N) :
    ∃ 𝔓' : ((Scheme.Modules.pullback p).obj M).ProjPresentation (p ≫ f) N,
      (∀ i, 𝔓'.σ i = (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤) (𝔓.σ i))
        ∧
      𝔓'.toProj = p ≫ 𝔓.toProj :=
  ⟨𝔓.pullAlong p, fun _ => rfl, rfl⟩

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
