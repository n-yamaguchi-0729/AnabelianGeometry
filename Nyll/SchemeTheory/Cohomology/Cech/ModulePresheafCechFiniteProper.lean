/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteIntegral
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitIsIntegral
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFinitePreimage
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.RingTheory.Noetherian.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech

/-! # Finiteness on closed supports in a proper scheme -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

theorem supportedIn_univ {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (F : OModulePresheaf f) : F.SupportedIn ⊤ := by
  intro U disjoint
  rw [Closeds.coe_top, Set.inter_univ] at disjoint
  have empty : U.val = ⊥ := SetLike.coe_injective disjoint
  have : Subsingleton Γ(X, U.val) := by rw [empty]; infer_instance
  exact Module.subsingleton Γ(X, U.val) _

theorem cechFinite_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
      [IsProper π]
    (F : OModulePresheaf π) (hc : F.IsCoherent) (hq : F.IsQuasicoherent) (K :
      V.OrderedAffineCover) :
    F.CechFinite K := by
  have onClosed (T : Closeds V)
      (integral : IsIntegral (Scheme.IdealSheafData.vanishingIdeal T).subscheme)
      (smaller : ∀ Z < T, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent →
        G.SupportedIn Z → G.CechFinite K) :
      (pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal T).subschemeι).CechFinite K := by
    let j := (Scheme.IdealSheafData.vanishingIdeal T).subschemeι
    have : IsIntegral (Scheme.IdealSheafData.vanishingIdeal T).subscheme := integral
    apply (cechFinite_pushforward_iff j (unit (j ≫ π)) K).mpr
    apply cechFinite_unit_of_isIntegral_of_ih
    exact cechFinite_preimage_of_ih π K smaller
  exact cechFinite_of_forall_integral π K (fun T _ => onClosed T) ⊤ F hc hq F.supportedIn_univ

end AlgebraicGeometry.OModulePresheaf
