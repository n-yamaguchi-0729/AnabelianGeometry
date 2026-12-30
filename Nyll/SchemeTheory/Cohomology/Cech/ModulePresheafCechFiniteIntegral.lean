/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafIdealFiltration
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafHasDevissageStep
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFinitePushforward
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafQuasicoherentIdealPow
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModulePresheafAffSESConnectingHom
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Noetherian.Basic
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset

/-! # Finiteness via minimal closed supports and nilpotent filtrations -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

section Filtration

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

/-- Only the underlying subset of the vertices matters for a finite intersection. -/
private theorem finite_intersections (K : V.OrderedAffineCover) :
    {U : V.affineOpens | ∃ i, ∃ s : K.Idx i, U.val = K.inter s}.Finite := by
  classical
  let meet (T : Set K.ι) := ⨅ a ∈ T, K.U a
  refine Set.Finite.of_finite_image (f := fun U : V.affineOpens => U.val)
    ((Set.finite_range meet).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨U, ⟨i, s, eq⟩, rfl⟩
  refine ⟨Set.range s.val, ?_⟩
  change meet (Set.range s.val) = U.val
  rw [eq]
  unfold meet Scheme.OrderedOpenFamily.inter
  apply le_antisymm
  · exact le_iInf fun j => (iInf_le _ (s.val j)).trans (iInf_le _ (Set.mem_range_self j))
  · refine le_iInf₂ ?_
    rintro _ ⟨j, rfl⟩
    exact iInf_le _ j

theorem cechFinite_of_forall_cechFinite_idealPowQuot [IsNoetherianRing R] [IsSeparated π]
    [IsLocallyNoetherian V] (K : V.OrderedAffineCover) (Y : Closeds V) (F : OModulePresheaf π)
    (hFc : F.IsCoherent) (hFq : F.IsQuasicoherent) (hFs : F.SupportedIn Y)
    (hStep : ∀ k, (idealPowQuot π (Scheme.IdealSheafData.vanishingIdeal Y) F k).CechFinite K) :
    F.CechFinite K := by
  let I := Scheme.IdealSheafData.vanishingIdeal Y
  by_contra fail
  have persists (n : ℕ) : ¬ (idealPow π I F n).CechFinite K := by
    induction n with
    | zero =>
      exact fun h => fail (cechFinite_of_affSES_right (idealPowZeroSES π I F) K
        ((zero π).cechFinite_of_subsingleton_cochain K fun _ => inferInstance) h)
    | succ n ih =>
      exact fun h => ih (cechFinite_of_affSES_mid (idealPowSES π I F n) K h (hStep n))
  let T := {U : V.affineOpens | ∃ i, ∃ s : K.Idx i, U.val = K.inter s}
  have : Finite T := (finite_intersections K).to_subtype
  choose index vanish using fun U : T => exists_idealPowSub_eq_bot π Y F hFc hFq hFs U.val
  obtain ⟨n, bound⟩ := Finite.exists_le index
  apply persists n
  apply cechFinite_of_subsingleton_cochain
  intro i
  constructor
  intro a b
  funext s
  let U : T := ⟨K.affineInter π s, i, s, rfl⟩
  have zero : idealPowSub π I F n (K.inter s) = ⊥ :=
    bot_unique ((idealPowSub_antitone π I F (bound U) _).trans_eq (vanish U))
  have : Subsingleton ↥(idealPowSub π I F n (K.inter s)) := by rw [zero]; infer_instance
  exact @Subsingleton.elim _ this (a s) (b s)

end Filtration

theorem cechFinite_of_forall_integral
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    (K : V.OrderedAffineCover)
    (hInt : ∀ Z₀ : TopologicalSpace.Closeds V, (Z₀ : Set V).Nonempty →
      IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme →
      (∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
        G.CechFinite K) →
      (OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
        Z₀).subschemeι).CechFinite K) :
    ∀ (Y : TopologicalSpace.Closeds V) (F : OModulePresheaf π),
      F.IsCoherent → F.IsQuasicoherent → F.SupportedIn Y → F.CechFinite K := by
  have : IsNoetherian V := LocallyOfFiniteType.isNoetherian π
  let bad := {Y : Closeds V | ∃ F : OModulePresheaf π, F.IsCoherent ∧ F.IsQuasicoherent ∧
    F.SupportedIn Y ∧ ¬ F.CechFinite K}
  intro T G hc hq hs
  by_contra fails
  obtain ⟨Y, ⟨F, cf, qf, sf, fail⟩, minimal⟩ :=
    wellFounded_lt.has_min bad ⟨T, G, hc, hq, hs, fails⟩
  have good : ∀ Z < Y, ∀ H : OModulePresheaf π, H.IsCoherent → H.IsQuasicoherent →
      H.SupportedIn Z → H.CechFinite K := by
    intro Z lt H ch qh sh
    exact Classical.byContradiction fun no => minimal Z ⟨H, ch, qh, sh, no⟩ lt
  apply fail
  by_cases inhabited : (Y : Set V).Nonempty
  · refine cechFinite_of_forall_cechFinite_idealPowQuot π K Y F cf qf sf ?_
    intro k
    let I := Scheme.IdealSheafData.vanishingIdeal Y
    obtain ⟨S⟩ := hasDevissageStep π (idealPowQuot π I F k)
      (isCoherent_idealPowQuot π I F k cf) (isQuasicoherent_idealPowQuot π I F k qf)
      Y inhabited (supportedIn_idealPowQuot π I F k sf) (idealAnnihilates_idealPowQuot π I F k)
    refine cechFinite_of_affSES_mid S.ses K ?_
      (good _ S.Z₁_lt S.G₃ S.isCoherent_G₃ S.isQuasicoherent_G₃ S.supportedIn_G₃)
    have below := fun Z (lt : Z < S.Z₀) => good Z (lt_of_lt_of_le lt S.Z₀_le)
    exact cechFinite_pushforward_of_isIntegral_of_ih π K S.Z₀_nonempty S.isIntegral
      (hInt S.Z₀ S.Z₀_nonempty S.isIntegral below) below S.H
      S.isCoherent_pushforward S.isQuasicoherent_pushforward
  · refine F.cechFinite_of_subsingleton_cochain K fun i => ⟨fun a b => funext fun s => ?_⟩
    have := sf (K.affineInter π s) (by
      rw [Set.not_nonempty_iff_eq_empty.mp inhabited, Set.inter_empty])
    exact @Subsingleton.elim _ this (a s) (b s)

end AlgebraicGeometry.OModulePresheaf
