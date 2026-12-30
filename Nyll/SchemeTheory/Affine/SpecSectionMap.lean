/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Section maps for morphisms involving spectra

The ΓSpec conversion is performed in this generic owner. The exported
constructor and its equations keep that intermediate section ring out of
callers that use the resulting morphism.

A commutative square over a quotient of a local base also lifts units on global sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The actual global-section map of a morphism from an affine spectrum.
Its intermediate sections of `Spec S` stay inside this generic constructor. -/
def specLiftSectionMap {S : Type u} [CommRing S] {X : Scheme.{u}}
    (l : Spec (.of S) ⟶ X) : Γ(X, ⊤) ⟶ CommRingCat.of S :=
  l.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom

theorem specLiftSectionMap_comp_endomorphism
    {S : Type u} [CommRing S] {X : Scheme.{u}}
    (l : Spec (.of S) ⟶ X) (τ : S →+* S)
    (hl : Spec.map (CommRingCat.ofHom τ) ≫ l = l) :
    specLiftSectionMap l ≫ CommRingCat.ofHom τ = specLiftSectionMap l := by
  let e : Γ(Spec (.of S), ⊤) ⟶ CommRingCat.of S :=
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom
  change (l.appTop ≫ e) ≫ CommRingCat.ofHom τ = l.appTop ≫ e
  calc
    (l.appTop ≫ e) ≫ CommRingCat.ofHom τ =
        l.appTop ≫ (e ≫ CommRingCat.ofHom τ) := Category.assoc _ _ _
    _ = l.appTop ≫ ((Spec.map (CommRingCat.ofHom τ)).appTop ≫ e) :=
      congrArg (fun k : Γ(Spec (.of S), ⊤) ⟶ CommRingCat.of S => l.appTop ≫ k)
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom τ)).symm
    _ = (l.appTop ≫ (Spec.map (CommRingCat.ofHom τ)).appTop) ≫ e :=
      (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom τ) ≫ l).appTop ≫ e :=
      congrArg (fun k : Γ(X, ⊤) ⟶ Γ(Spec (.of S), ⊤) => k ≫ e)
        (Scheme.Hom.comp_appTop (Spec.map (CommRingCat.ofHom τ)) l).symm
    _ = l.appTop ≫ e :=
      congrArg (fun k : Spec (.of S) ⟶ X => k.appTop ≫ e) hl

/-- The section-map constructor on an actual affine spectrum morphism is
the native ΓSpec map of its ring homomorphism. -/
theorem specLiftSectionMap_specMap
    {B S : Type u} [CommRing B] [CommRing S] (g : B →+* S) :
    specLiftSectionMap (Spec.map (CommRingCat.ofHom g)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom ≫ CommRingCat.ofHom g :=
  Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g)

/-- Evaluating the actual section map of an affine spectrum morphism returns
exactly its original ring-category morphism. -/
theorem specLiftSectionMap_affine {B S : CommRingCat.{u}} (g : B ⟶ S) :
    (Scheme.ΓSpecIso B).inv ≫ specLiftSectionMap (Spec.map g) = g := by
  change (Scheme.ΓSpecIso B).inv ≫
    ((Spec.map g).appTop ≫ (Scheme.ΓSpecIso S).hom) = g
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- Lift a unit on the lower scheme through a quotient of the local base using the
original structural maps on global sections. -/
theorem exists_isUnit_appTop_eq_of_bijective_of_surjective_of_ker_le_maximalIdeal
    {B₁ B₀ : Type} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀) (hπ : Function.Surjective π) (hI : RingHom.ker π ≤ IsLocalRing.maximalIdeal B₁)
    {X X₀ : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of B₁)) (f₀ : X₀ ⟶ Spec (CommRingCat.of B₀)) (g
      : X₀ ⟶ X)
    (hg : g ≫ f = f₀ ≫ Spec.map (CommRingCat.ofHom π))
    (_h₁ : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B₁)).inv ≫ f.appTop).hom)
    (h₀ : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ f₀.appTop).hom)
    (s : Γ(X₀, ⊤)) (hs : IsUnit s) :
    ∃ u : Γ(X, ⊤), IsUnit u ∧ g.appTop.hom u = s := by
  let α := (Scheme.ΓSpecIso (CommRingCat.of B₁)).inv ≫ f.appTop
  let α₀ := (Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ f₀.appTop
  have hα : α ≫ g.appTop = CommRingCat.ofHom π ≫ α₀ := by
    dsimp only [α, α₀]
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hg, Scheme.Hom.comp_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc]
  have hlocal : IsLocalHom π := by
    rw [RingHom.isLocalHom_iff_ker_le_jacobson hπ, IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hI
  let e₀ := RingEquiv.ofBijective α₀.hom h₀
  obtain ⟨b, hb⟩ := hπ (e₀.symm s)
  have hπb : IsUnit (π b) := by
    rw [hb]
    exact hs.map e₀.symm
  refine ⟨α.hom b, (hlocal.map_nonunit b hπb).map α.hom, ?_⟩
  calc
    g.appTop.hom (α.hom b) = e₀ (π b) :=
      congrArg (fun k : CommRingCat.of B₁ ⟶ Γ(X₀, ⊤) => k.hom b) hα
    _ = e₀ (e₀.symm s) := congrArg e₀ hb
    _ = s := e₀.apply_symm_apply s

end AlgebraicGeometry
