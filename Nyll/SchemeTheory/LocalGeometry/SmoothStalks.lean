/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.AffineScheme
public import StacksFrontier.RingTheory.Smooth.Normal

import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

/-!
# Normal stalks under smooth morphisms

Normality ascends along a smooth morphism to a normal affine scheme, so its source
stalks are integrally closed domains.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

theorem _root_.AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk
    {U S : Scheme.{u}} (f : U ⟶ S) [Smooth f]
    [IsAffine S] [IsDomain Γ(S, ⊤)] [IsIntegrallyClosed Γ(S, ⊤)] (y : U) :
    IsDomain (U.presheaf.stalk y) ∧ IsIntegrallyClosed (U.presheaf.stalk y) := by
  have : IsNormal S := isNormal_of_isNormalRing_appTop (IsNormalRing.of_isIntegrallyClosed Γ(S, ⊤))
  have h := isNormal_of_smooth_of_isAffine f
  exact ⟨h.stalk_isDomain y, h.stalk_normal y⟩

/-- A smooth scheme over a field has integrally closed domain stalks. -/
theorem _root_.AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] (x : X) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  have : IsNormal (Spec (CommRingCat.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  have h := isNormal_of_smooth_of_isAffine f
  exact ⟨h.stalk_isDomain x, h.stalk_normal x⟩
