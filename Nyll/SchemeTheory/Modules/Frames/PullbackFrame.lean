/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection

import Nyll.SchemeTheory.Modules.LocalMorphisms

/-! # Pulling back a global frame over an open

The section map from the unit is the Stacks global-section equivalence.
Its naturality for pullback identifies the new multiplication map. The
local isomorphism therefore transports across the restricted square.
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Cech (pullbackSections)
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_bijective_smul_unit_app_of_bijective_smul
namespace AlgebraicGeometry.Scheme.Modules.FramePullback

scoped instance opensMap_final' {X Y : Scheme.{u}} (f : X ⟶ Y) : (Opens.map f.base).Final :=
  CategoryTheory.final_of_representablyFlat _

variable {Z : Scheme.{u}}

lemma isIso_restrict_smulHom (N : Z.Modules) (s : Γ(N, ⊤)) {V : Z.Opens}
    (hs : ∀ W : Z.Opens, W ≤ V → Function.Bijective fun g : Γ(Z, W) =>
      g • (N.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s : Γ(N, W))) :
    IsIso ((Modules.restrictFunctor V.ι).map (unitHomEquivTop N s)) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro W
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hs _ (V.ι_image_le W)

lemma isIso_pullback_smulHom (N : Z.Modules) (s : Γ(N, ⊤)) {V : Z.Opens}
    (hs : ∀ W : Z.Opens, W ≤ V → Function.Bijective fun g : Γ(Z, W) =>
      g • (N.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s : Γ(N, W))) :
    IsIso ((Modules.pullback V.ι).map (unitHomEquivTop N s)) :=
  (NatIso.isIso_map_iff (restrictFunctorIsoPullback V.ι) _).mp (isIso_restrict_smulHom N s hs)

variable {X X' : Scheme.{u}} (p : X' ⟶ X) (M : X.Modules)

theorem nativePushforwardRightAdjoint :
    (SheafOfModules.pushforward.{u} p.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction p).isRightAdjoint

attribute [local instance] nativePushforwardRightAdjoint

/-- Restricting base change transports any morphism invertible on the chart. -/
private theorem transport {A B : X.Modules} (g : A ⟶ B) (U : X.Opens)
    (hg : IsIso ((Modules.pullback U.ι).map g)) :
    IsIso ((Modules.pullback (p ⁻¹ᵁ U).ι).map ((Modules.pullback p).map g)) := by
  have square := (Modules.pullbackComp (p ∣_ U) U.ι) ≪≫
    Modules.pullbackCongr (morphismRestrict_ι p U) ≪≫ (Modules.pullbackComp (p ⁻¹ᵁ U).ι p).symm
  exact (NatIso.isIso_map_iff square g).mp (Functor.map_isIso (Modules.pullback (p ∣_ U)) _)

lemma unitIso_hom_comp_smulHom (s : Γ(M, ⊤)) :
    (pullbackUnitIso p).hom ≫ unitHomEquivTop ((Modules.pullback p).obj M)
      (pullbackSections p M ⊤ s) =
      (Modules.pullback p).map (unitHomEquivTop M s) := by
  have natural := pullbackUnitIso_sections_naturality p M ((Modules.pullback p).obj M) (𝟙 _) s
  rw [Adjunction.homEquiv_id, Category.comp_id] at natural
  change (pullbackUnitIso p).hom ≫ unitHomEquivTop ((Modules.pullback p).obj M)
    (((Modules.pullback p).obj M).presheaf.map (𝟙 (op ⊤)) (pullbackSections p M ⊤ s)) =
      (Modules.pullback p).map (unitHomEquivTop M s) at natural
  rw [((Modules.pullback p).obj M).presheaf.map_id] at natural
  exact natural

lemma smulHom_eta_eq (s : Γ(M, ⊤)) :
    unitHomEquivTop ((Modules.pullback p).obj M)
      (pullbackSections p M ⊤ s) =
      (pullbackUnitIso p).inv ≫ (Modules.pullback p).map (unitHomEquivTop M s) := by
  rw [← unitIso_hom_comp_smulHom, Iso.inv_hom_id_assoc]

lemma isIso_pullback_smulHom_eta (s : Γ(M, ⊤)) {V : X.Opens}
    (hs : ∀ W : X.Opens, W ≤ V → Function.Bijective fun g : Γ(X, W) =>
      g • (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s : Γ(M, W))) :
    IsIso ((Modules.pullback (p ⁻¹ᵁ V).ι).map
      (unitHomEquivTop ((Modules.pullback p).obj M) (pullbackSections p M ⊤ s))) := by
  have h := transport p (unitHomEquivTop M s) V (isIso_pullback_smulHom M s hs)
  rw [smulHom_eta_eq, Functor.map_comp]
  infer_instance

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs in
open Scheme_Modules_Hom_isIso_of_forall_exists_isIso_pullback_map in
open AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.Scheme.Modules.bijective_smul_unit_app_of_bijective_smul
    {X X' : Scheme.{u}} (p : X' ⟶ X) (M : X.Modules) (σ : Γ(M, ⊤)) {V : X.Opens}
    (hσ : ∀ W : X.Opens, W ≤ V →
      Function.Bijective fun g : Γ(X, W) =>
        g • (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ : Γ(M, W)))
    (W' : X'.Opens) (hW' : W' ≤ p ⁻¹ᵁ V) :
    Function.Bijective fun g : Γ(X', W') =>
      g • (((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤) σ) :
          Γ((Scheme.Modules.pullback p).obj M, W')) :=
  by
    let g := unitHomEquivTop ((Modules.pullback p).obj M) (pullbackSections p M ⊤ σ)
    have : IsIso (g.app W') := isIso_app_of_isIso_pullback_ι_map g (p ⁻¹ᵁ V)
      (isIso_pullback_smulHom_eta p M σ hσ) W' hW'
    exact ConcreteCategory.bijective_of_isIso (g.app W')

end AlgebraicGeometry.Scheme.Modules.FramePullback

end Scheme_Modules_bijective_smul_unit_app_of_bijective_smul
end AlgebraicCurves.Geometry.Sheaves.Proofs
