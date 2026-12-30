/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.Convert
public import Mathlib.Topology.Category.TopCat.Basic

/-! # Reconstructing a point from its map on affine coordinates -/

public section

open CategoryTheory
universe u
namespace AlgebraicGeometry.IsAffineOpen

/-- The spectrum of the coordinate map recovers any affine test morphism
landing in the chart, independently of the choice of base scheme. -/
theorem fromSpec_coordinates {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    {B : CommRingCat.{u}} (p : Spec B ⟶ X) (hp : ⊤ ≤ p ⁻¹ᵁ W) :
    Spec.map (p.appLE W ⊤ hp ≫ (Scheme.ΓSpecIso B).hom) ≫ hW.fromSpec = p := by
  rw [Spec.map_comp, Category.assoc, SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) hp,
    fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

theorem eq_of_appLE_eq_and_exists_appLE_eq_of_ringHom
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
    (W : X.Opens) (hW : IsAffineOpen W) :
    (∀ (p q : Spec (CommRingCat.of K) ⟶ X), p ≫ f = 𝟙 _ → q ≫ f = 𝟙 _ →
      ∀ (hp : ⊤ ≤ p ⁻¹ᵁ W) (hq : ⊤ ≤ q ⁻¹ᵁ W),
        p.appLE W ⊤ hp ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom =
          q.appLE W ⊤ hq ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom → p = q) ∧
    (∀ ν : Γ(X, W) →+* K,
        ν.comp ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ W le_top).hom = RingHom.id K →
        ∃ (p : Spec (CommRingCat.of K) ⟶ X) (_ : p ≫ f = 𝟙 _) (hp : ⊤ ≤ p ⁻¹ᵁ W),
          (p.appLE W ⊤ hp ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom = ν) := by
  constructor
  · intro p q _ _ hp hq eq
    exact (hW.fromSpec_coordinates p hp).symm.trans
      ((congrArg (fun φ => Spec.map φ ≫ hW.fromSpec) eq).trans (hW.fromSpec_coordinates q hq))
  · intro ν hsplit
    let a := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ W le_top
    have factor : Spec.map a = hW.fromSpec ≫ f := by
      unfold a
      rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← fromSpec_top]
      exact SpecMap_appLE_fromSpec f (isAffineOpen_top _) hW le_top
    let p := Spec.map (CommRingCat.ofHom ν) ≫ hW.fromSpec
    have hp : ⊤ ≤ p ⁻¹ᵁ W := by
      suffices h : p ⁻¹ᵁ W = ⊤ from h.ge
      unfold p
      rw [Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self, Scheme.Hom.preimage_top]
    refine ⟨p, ?_, hp, ?_⟩
    · have eq : a ≫ CommRingCat.ofHom ν = 𝟙 _ :=
        congrArg CommRingCat.ofHom hsplit
      unfold p
      rw [Category.assoc, ← factor, ← Spec.map_comp, eq, Spec.map_id]
    · have eq := (cancel_mono hW.fromSpec).mp (hW.fromSpec_coordinates p hp :
          Spec.map (p.appLE W ⊤ hp ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫ hW.fromSpec =
            Spec.map (CommRingCat.ofHom ν) ≫ hW.fromSpec)
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)

end AlgebraicGeometry.IsAffineOpen
