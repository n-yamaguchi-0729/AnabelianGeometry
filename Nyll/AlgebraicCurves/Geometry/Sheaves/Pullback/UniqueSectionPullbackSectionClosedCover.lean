/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.IsClosedImmersionAppInjectiveAppPullbackEqReduced
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
import Mathlib.Tactic.Choose
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiSeparated.LocalizedRestriction

/-! # Descent of a section across a reduced closed cover

Evaluate the given morphisms from the tensor unit directly on each frame
domain. The compatibility of the two coefficients follows by transport of
the morphisms on the fibre product. Uniqueness in each frame gives both
compatibility on intersections and uniqueness of the glued morphism.
-/

public section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.ZeroSchemeBC
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_pullbackLocalSection.PicTanH
  (pullbackComp_hom_app_app_pullbackLocalSection)

namespace AlgebraicGeometry.Scheme.Modules
namespace ClosedSection
variable {X Y Z : Scheme.{u}} {L : X.Modules} {U : X.Opens}

private theorem coordinates {e : Γ(L, U)} (he : IsFrameOn e U) :
    Function.Bijective (fun a : Γ(X, U) => a • e) := by
  have h := he.bijective le_rfl le_rfl
  change Function.Bijective (fun a : Γ(X, U) => a • LocalTrivialization.rM L le_rfl e) at h
  rwa [LocalTrivialization.rM_self] at h

private theorem compare {p q : Y ⟶ X} (h : p = q)
    (r : 𝟙_ Y.Modules ⟶ (Modules.pullback p).obj L)
    (s : 𝟙_ Y.Modules ⟶ (Modules.pullback q).obj L)
    (eq : r ≫ ((pullbackCongr h).app L).hom = s)
    {e : Γ(L, U)} (he : IsFrameOn e U)
    (a : Γ(Y, p ⁻¹ᵁ U)) (b : Γ(Y, q ⁻¹ᵁ U))
    (ha : sectionAt r (p ⁻¹ᵁ U) = a • pullbackLocalSection p e)
    (hb : sectionAt s (q ⁻¹ᵁ U) = b • pullbackLocalSection q e) :
    Y.presheaf.map (eqToHom (congrArg (fun f : Y ⟶ X => f ⁻¹ᵁ U) h.symm)).op a = b := by
  subst q
  change r ≫ 𝟙 _ = s at eq
  rw [Category.comp_id] at eq
  subst s
  have ab := (coordinates (he.pullbackLocalSection p)).injective (show
    a • pullbackLocalSection p e = b • pullbackLocalSection p e from ha.symm.trans hb)
  exact (Stacks.AlgebraicGeometry.QcqsLocalizedRestriction.resRing_self
    (X := Y) (A := p ⁻¹ᵁ U) a).trans ab

private theorem twice (i : Y ⟶ X) (p : Z ⟶ Y)
    (σ : 𝟙_ Y.Modules ⟶ (Modules.pullback i).obj L) (e : Γ(L, U))
    {a : Γ(Y, i ⁻¹ᵁ U)} (ha : a • pullbackLocalSection i e = sectionAt σ (i ⁻¹ᵁ U)) :
    sectionAt (pullbackUnitHom p σ ≫ ((pullbackComp p i).app L).hom) ((p ≫ i) ⁻¹ᵁ U) =
      (show Γ(Z, (p ≫ i) ⁻¹ᵁ U) from p.app (i ⁻¹ᵁ U) a) • pullbackLocalSection (p ≫ i) e := by
  change ((pullbackComp p i).hom.app L).app (p ⁻¹ᵁ (i ⁻¹ᵁ U))
    (sectionAt (pullbackUnitHom p σ) (p ⁻¹ᵁ (i ⁻¹ᵁ U))) = _
  rw [pullbackSection_app, ← ha, pullbackLocalSection_smul, Hom.app_smul,
    pullbackComp_hom_app_app_pullbackLocalSection]
  rfl

private theorem smaller (i : Y ⟶ X) (σ : 𝟙_ Y.Modules ⟶ (Modules.pullback i).obj L)
    {s : Γ(L, U)} (eq : pullbackLocalSection i s = sectionAt σ (i ⁻¹ᵁ U))
    {W : X.Opens} (j : W ≤ U) :
    pullbackLocalSection i (L.presheaf.map (homOfLE j).op s) = sectionAt σ (i ⁻¹ᵁ W) := by
  rw [← map_homOfLE_pullbackLocalSection, eq, sectionAt_res]

private theorem separate (i : Y ⟶ X) (j : Z ⟶ X)
    (inj : Function.Injective fun a : Γ(X, U) => (i.app U a, j.app U a))
    {e : Γ(L, U)} (he : IsFrameOn e U) {s t : Γ(L, U)}
    (hi : pullbackLocalSection i s = pullbackLocalSection i t)
    (hj : pullbackLocalSection j s = pullbackLocalSection j t) : s = t := by
  obtain ⟨a, rfl⟩ := (coordinates he).surjective s
  obtain ⟨b, rfl⟩ := (coordinates he).surjective t
  rw [pullbackLocalSection_smul, pullbackLocalSection_smul] at hi hj
  exact congrArg (fun r : Γ(X, U) => r • e) (inj (Prod.ext
    ((coordinates (he.pullbackLocalSection i)).injective hi)
    ((coordinates (he.pullbackLocalSection j)).injective hj)))

private theorem check (i : Y ⟶ X) (σ : 𝟙_ Y.Modules ⟶ (Modules.pullback i).obj L)
    (τ : 𝟙_ X.Modules ⟶ L) (W : X → X.Opens) (cover : ∀ x, x ∈ W x)
    (test : ∀ x, pullbackLocalSection i (sectionAt τ (W x)) = sectionAt σ (i ⁻¹ᵁ W x)) :
    pullbackUnitHom i τ = σ := by
  let M := (Modules.pullback i).obj L
  let F : TopCat.Sheaf Ab Y.carrier := ⟨M.presheaf, M.isSheaf⟩
  apply (unitHomEquivTop M).symm.injective
  change sectionAt (pullbackUnitHom i τ) ⊤ = sectionAt σ ⊤
  refine F.eq_of_locally_eq' (fun x => i ⁻¹ᵁ W x) ⊤ (fun _ => homOfLE le_top)
    (fun y _ => Opens.mem_iSup.mpr ⟨i.base y, cover _⟩) _ _ fun x => ?_
  exact (sectionAt_res _ _).trans ((pullbackSection_app i τ (W x)).trans
    ((test x).trans (sectionAt_res _ _).symm))

end ClosedSection
open ClosedSection

theorem exists_unique_section_of_pullbackSection_closedCover
    {X Z₁ Z₂ : Scheme.{u}} (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion
      i₂] [IsReduced X]
    (hcover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (σ₁ : 𝟙_ Z₁.Modules ⟶ (Scheme.Modules.pullback i₁).obj L) (σ₂ : 𝟙_ Z₂.Modules ⟶
      (Scheme.Modules.pullback i₂).obj L)
    (hagree : Scheme.Modules.pullbackUnitHom (pullback.fst i₁ i₂) σ₁ ≫
        ((Scheme.Modules.pullbackComp (pullback.fst i₁ i₂) i₁).app L).hom ≫
          ((Scheme.Modules.pullbackCongr (pullback.condition (f := i₁) (g := i₂))).app L).hom =
      Scheme.Modules.pullbackUnitHom (pullback.snd i₁ i₂) σ₂ ≫
        ((Scheme.Modules.pullbackComp (pullback.snd i₁ i₂) i₂).app L).hom) :
    ∃ σ : 𝟙_ X.Modules ⟶ L, Scheme.Modules.pullbackUnitHom i₁ σ = σ₁ ∧
      Scheme.Modules.pullbackUnitHom i₂ σ = σ₂ ∧
      ∀ σ' : 𝟙_ X.Modules ⟶ L, Scheme.Modules.pullbackUnitHom i₁ σ' = σ₁ →
        Scheme.Modules.pullbackUnitHom i₂ σ' = σ₂ → σ' = σ := by
  classical
  let p := pullback.fst i₁ i₂
  let q := pullback.snd i₁ i₂
  have h : p ≫ i₁ = q ≫ i₂ := pullback.condition
  have ring := IsClosedImmersion.app_injective_and_exists_of_app_pullback_eq_of_isReduced
    i₁ i₂ hcover
  choose W e cover basis using fun x : X => hL.exists_isFrameOn x
  have localLift (x : X) : ∃ t : Γ(L, W x),
      pullbackLocalSection i₁ t = sectionAt σ₁ (i₁ ⁻¹ᵁ W x) ∧
      pullbackLocalSection i₂ t = sectionAt σ₂ (i₂ ⁻¹ᵁ W x) := by
    obtain ⟨a, ha⟩ := (coordinates ((basis x).pullbackLocalSection i₁)).surjective
      (sectionAt σ₁ (i₁ ⁻¹ᵁ W x))
    obtain ⟨b, hb⟩ := (coordinates ((basis x).pullbackLocalSection i₂)).surjective
      (sectionAt σ₂ (i₂ ⁻¹ᵁ W x))
    have agree := ClosedSection.compare h
      (pullbackUnitHom p σ₁ ≫ ((pullbackComp p i₁).app L).hom)
      (pullbackUnitHom q σ₂ ≫ ((pullbackComp q i₂).app L).hom)
      ((Category.assoc _ _ _).trans hagree) (basis x) (p.app _ a) (q.app _ b)
      (twice i₁ p σ₁ (e x) ha) (twice i₂ q σ₂ (e x) hb)
    obtain ⟨c, hc, hc'⟩ := (ring (W x)).2 a b agree
    exact ⟨c • e x, by rw [pullbackLocalSection_smul, hc]; exact ha,
      by rw [pullbackLocalSection_smul, hc']; exact hb⟩
  choose t left right using localLift
  let F : TopCat.Sheaf Ab X.carrier := ⟨L.presheaf, L.isSheaf⟩
  have compatible : TopCat.Presheaf.IsCompatible F.obj W t := by
    intro x y
    exact separate i₁ i₂ (ring (W x ⊓ W y)).1
      (((basis x).map (homOfLE inf_le_left)).mono inf_le_left)
      ((smaller i₁ σ₁ (left x) inf_le_left).trans (smaller i₁ σ₁ (left y) inf_le_right).symm)
      ((smaller i₂ σ₂ (right x) inf_le_left).trans (smaller i₂ σ₂ (right y) inf_le_right).symm)
  obtain ⟨s, hs, unique⟩ := F.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.mpr ⟨x, cover x⟩) t compatible
  obtain ⟨τ, hτ⟩ := (unitHomEquivTop L).symm.surjective s
  change sectionAt τ ⊤ = s at hτ
  have chart (x : X) : sectionAt τ (W x) = t x :=
    (sectionAt_res τ (homOfLE le_top)).symm.trans
      ((congrArg (L.presheaf.map (homOfLE le_top).op) hτ).trans (hs x))
  refine ⟨τ, ClosedSection.check i₁ σ₁ τ W cover (fun x => by rw [chart]; exact left x),
    ClosedSection.check i₂ σ₂ τ W cover (fun x => by rw [chart]; exact right x), ?_⟩
  intro τ' h₁ h₂
  apply (unitHomEquivTop L).symm.injective
  change sectionAt τ' ⊤ = sectionAt τ ⊤
  rw [hτ]
  apply unique
  intro x
  refine (sectionAt_res τ' (homOfLE le_top)).trans
    (separate i₁ i₂ (ring (W x)).1 (basis x) ?_ ?_)
  · rw [← pullbackSection_app, h₁, left]
  · rw [← pullbackSection_app, h₂, right]

end AlgebraicGeometry.Scheme.Modules
