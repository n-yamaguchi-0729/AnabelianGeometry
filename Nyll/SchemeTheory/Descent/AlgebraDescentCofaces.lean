/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The first three terms of the Čech diagram for modules

The two algebra inclusions serve twice, initially as maps from the
algebra itself and then after tensoring on the left. Scalar extension
along composites is compared by isomorphisms of module categories.
-/

@[expose] public section

open CategoryTheory TensorProduct

noncomputable section

universe u

namespace Algebra.DescentCofaces

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Ring at the pairwise overlap. -/
abbrev R₂ : CommRingCat.{u} := CommRingCat.of (B ⊗[A] B)

/-- Ring at the threefold overlap. -/
abbrev R₃ : CommRingCat.{u} := CommRingCat.of (B ⊗[A] (B ⊗[A] B))

/-- Insert the unit on the right of a coefficient. -/
def firstFactor : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft

/-- Insert the unit on the left of a coefficient. -/
def secondFactor : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight

/-- Fix the first coefficient and extend the second along an algebra map. -/
def onSecond (j : B →ₐ[A] B ⊗[A] B) : R₂ A B ⟶ R₃ A B :=
  CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A B) j).toRingHom

/-- Map associated to the first projection. -/
def i₁ : CommRingCat.of B ⟶ R₂ A B := CommRingCat.ofHom (firstFactor A B).toRingHom

/-- Map associated to the second projection. -/
def i₂ : CommRingCat.of B ⟶ R₂ A B := CommRingCat.ofHom (secondFactor A B).toRingHom

/-- Retain the last two entries. -/
def c₂₃ : R₂ A B ⟶ R₃ A B :=
  CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    (B ⊗[A] B) →ₐ[A] B ⊗[A] (B ⊗[A] B)).toRingHom

/-- Retain the first two entries. -/
def c₁₂ : R₂ A B ⟶ R₃ A B := onSecond A B (firstFactor A B)

/-- Retain the outer entries. -/
def c₁₃ : R₂ A B ⟶ R₃ A B := onSecond A B (secondFactor A B)

theorem i₁_comp_algebraMap_eq :
    (i₁ A B).hom.comp (algebraMap A B) = (i₂ A B).hom.comp (algebraMap A B) :=
  RingHom.ext fun a => ((firstFactor A B).commutes a).trans ((secondFactor A B).commutes a).symm

theorem algebraMap_i₁_eq_i₂ :
    CommRingCat.ofHom (algebraMap A B) ≫ i₁ A B = CommRingCat.ofHom (algebraMap A B) ≫ i₂ A B :=
  congrArg (fun g : A →+* B ⊗[A] B => CommRingCat.ofHom g) (i₁_comp_algebraMap_eq A B)

@[simp] theorem i₁_apply (b : B) : (i₁ A B).hom b = b ⊗ₜ 1 :=
  rfl

@[simp] theorem i₂_apply (b : B) : (i₂ A B).hom b = 1 ⊗ₜ b :=
  rfl

@[simp] theorem c₂₃_tmul (b b' : B) : (c₂₃ A B).hom (b ⊗ₜ b') = 1 ⊗ₜ (b ⊗ₜ b') :=
  rfl

@[simp] theorem c₁₂_tmul (b b' : B) : (c₁₂ A B).hom (b ⊗ₜ b') = b ⊗ₜ (b' ⊗ₜ 1) :=
  rfl

@[simp] theorem c₁₃_tmul (b b' : B) : (c₁₃ A B).hom (b ⊗ₜ b') = b ⊗ₜ (1 ⊗ₜ b') :=
  rfl

theorem i₂_c₁₂ : i₂ A B ≫ c₁₂ A B = i₁ A B ≫ c₂₃ A B :=
  rfl

theorem i₂_c₁₃ : i₂ A B ≫ c₁₃ A B = i₂ A B ≫ c₂₃ A B :=
  rfl

theorem i₁_c₁₂ : i₁ A B ≫ c₁₂ A B = i₁ A B ≫ c₁₃ A B :=
  rfl

/-- The isomorphism following two factorizations of one scalar extension. -/
def comparisonIso {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g k : S →+* T) (e : g.comp f = k.comp f) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M) ≅
    (ModuleCat.extendScalars k).obj ((ModuleCat.extendScalars f).obj M) :=
  ((ModuleCat.extendScalarsComp f g).app M).symm ≪≫
    eqToIso (congrArg (fun p : R →+* T => (ModuleCat.extendScalars p).obj M) e) ≪≫
    (ModuleCat.extendScalarsComp f k).app M

/-- Forward arrow of the comparison isomorphism. -/
noncomputable def compareScalarExtensions
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g₁ g₂ : S →+* T) (h : g₁.comp f = g₂.comp f)
    (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars g₁).obj ((ModuleCat.extendScalars f).obj M) ⟶
      (ModuleCat.extendScalars g₂).obj ((ModuleCat.extendScalars f).obj M) :=
  (comparisonIso f g₁ g₂ h M).hom

/-- Descent arrow on the extension of a base module. -/
def canonical (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars (i₁ A B).hom).obj ((ModuleCat.extendScalars (algebraMap A B)).obj M) ⟶
      (ModuleCat.extendScalars (i₂ A B).hom).obj ((ModuleCat.extendScalars
        (algebraMap A B)).obj M) :=
  (comparisonIso (algebraMap A B) (i₁ A B).hom (i₂ A B).hom (i₁_comp_algebraMap_eq A B) M).hom

variable {A B}

/-- Extend an arrow along a third ring map, viewing both endpoints
as single extensions by means of the composition isomorphisms. -/
def extendArrow {R S D : Type u} [CommRing R] [CommRing S] [CommRing D]
    (f g : R →+* S) (k : S →+* D) (M : ModuleCat.{u} R)
    (p : (ModuleCat.extendScalars f).obj M ⟶ (ModuleCat.extendScalars g).obj M) :
    (ModuleCat.extendScalars (k.comp f)).obj M ⟶ (ModuleCat.extendScalars (k.comp g)).obj M :=
  ((ModuleCat.extendScalarsComp f k).app M).hom ≫ (ModuleCat.extendScalars k).map p ≫
    ((ModuleCat.extendScalarsComp g k).app M).inv

/-- Extend the gluing arrow to a chosen pair in the triple overlap. -/
def T (N : ModuleCat.{u} B) (c : R₂ A B ⟶ R₃ A B)
    (φ' : (ModuleCat.extendScalars (i₁ A B).hom).obj N ⟶ (ModuleCat.extendScalars (i₂ A B).hom).obj
      N) :
    (ModuleCat.extendScalars (i₁ A B ≫ c).hom).obj N ⟶ (ModuleCat.extendScalars (i₂ A B ≫
      c).hom).obj N :=
  extendArrow (i₁ A B).hom (i₂ A B).hom c.hom N φ'

/-- Compatibility of direct and successive changes of projection. -/
def Cocycle (N : ModuleCat.{u} B)
    (φ' : (ModuleCat.extendScalars (i₁ A B).hom).obj N ⟶ (ModuleCat.extendScalars (i₂ A B).hom).obj
      N) : Prop :=
  T N (c₁₂ A B) φ' ≫ T N (c₂₃ A B) φ' = T N (c₁₃ A B) φ'

end Algebra.DescentCofaces

end
