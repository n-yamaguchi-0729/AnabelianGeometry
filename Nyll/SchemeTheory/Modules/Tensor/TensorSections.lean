/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers

/-! # Bilinear operations on local sections

The sheaf tensor comparison has an adjoint map of presheaves.
Currying its component gives the bilinear pairing, with no choice of
local generators or affine presentation.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

local instance tensorSectionsPresheafModule (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (op U)) := (P.obj (op U)).isModule

/-- The adjoint of the comparison with the sheafified tensor product. -/
def tensorSectionsHom (L M : X.Modules) : L.val ⊗ M.val ⟶ (L ⊗ M).val :=
  (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app
    (L.val ⊗ M.val) ≫ (tensorIsoSheafify L M).hom.val

/-- Curry the linear component over the given open, before evaluating on sections. -/
def tensorSectionsBilin (L M : X.Modules) (U : X.Opens) :
    Γ(L, U) →ₗ[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U) :=
  TensorProduct.curry
    (show Γ(L, U) ⊗[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U) from
      ((tensorSectionsHom L M).app (op U)).hom)

section Sections

variable {L M : X.Modules} {U : X.Opens}

/-- Pair two sections using the section map of the sheaf tensor product. -/
def tensorSections (s : Γ(L, U)) (t : Γ(M, U)) : Γ(L ⊗ M, U) :=
  tensorSectionsBilin L M U s t

@[simp] lemma tensorSectionsBilin_apply (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSectionsBilin L M U s t = tensorSections s t := rfl

lemma tensorSections_add_left (s s' : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (s + s') t = tensorSections s t + tensorSections s' t :=
  map_add ((tensorSectionsBilin L M U).flip t) s s'

lemma tensorSections_add_right (s : Γ(L, U)) (t t' : Γ(M, U)) :
    tensorSections s (t + t') = tensorSections s t + tensorSections s t' :=
  map_add (tensorSectionsBilin L M U s) t t'

lemma tensorSections_smul_left (g : Γ(X, U)) (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (g • s) t = g • tensorSections s t :=
  LinearMap.map_smul ((tensorSectionsBilin L M U).flip t) g s

lemma tensorSections_smul_right (g : Γ(X, U)) (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections s (g • t) = g • tensorSections s t :=
  LinearMap.map_smul (tensorSectionsBilin L M U s) g t

@[simp] lemma tensorSections_zero_left (t : Γ(M, U)) : tensorSections (0 : Γ(L, U)) t = 0 :=
  map_zero ((tensorSectionsBilin L M U).flip t)

@[simp] lemma tensorSections_zero_right (s : Γ(L, U)) : tensorSections s (0 : Γ(M, U)) = 0 :=
  map_zero (tensorSectionsBilin L M U s)

lemma tensorSections_neg_left (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (-s) t = -tensorSections s t :=
  map_neg ((tensorSectionsBilin L M U).flip t) s

lemma tensorSections_neg_right (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections s (-t) = -tensorSections s t :=
  map_neg (tensorSectionsBilin L M U s) t

lemma tensorSections_sum_left {ι : Type*} (S : Finset ι) (s : ι → Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (∑ i ∈ S, s i) t = ∑ i ∈ S, tensorSections (s i) t :=
  map_sum ((tensorSectionsBilin L M U).flip t) s S

lemma tensorSections_sum_right {ι : Type*} (S : Finset ι) (s : Γ(L, U)) (t : ι → Γ(M, U)) :
    tensorSections s (∑ i ∈ S, t i) = ∑ i ∈ S, tensorSections s (t i) :=
  map_sum (tensorSectionsBilin L M U s) t S

lemma map_tensorSections {V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) (t : Γ(M, U)) :
    (L ⊗ M).presheaf.map i.op (tensorSections s t) =
      tensorSections (L.presheaf.map i.op s) (M.presheaf.map i.op t) :=
  (PresheafOfModules.naturality_apply (tensorSectionsHom L M) i.op
    ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U)))).symm

lemma map_homOfLE_tensorSections {V : X.Opens} (h : V ≤ U) (s : Γ(L, U)) (t : Γ(M, U)) :
    (L ⊗ M).presheaf.map (homOfLE h).op (tensorSections s t) =
      tensorSections (L.presheaf.map (homOfLE h).op s) (M.presheaf.map (homOfLE h).op t) :=
  map_tensorSections (homOfLE h) s t

end Sections

section Pow

variable {L : X.Modules} {U : X.Opens}

variable (U) in
/-- The section of the unit module represented by the constant function one. -/
def unitSection : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))

@[simp] lemma map_unitSection {V : X.Opens} (i : V ⟶ U) :
    (𝟙_ X.Modules).presheaf.map i.op (unitSection U) = unitSection V :=
  (X.presheaf.map i.op).hom.map_one

lemma smul_unitSection (g : Γ(X, U)) : g • unitSection U = (g : Γ(X, U)) :=
  mul_one g

lemma smul_unitSection_bijective : Function.Bijective fun g : Γ(X, U) => g • unitSection U := by
  change Function.Bijective (fun g : Γ(X, U) => g * 1)
  simp only [mul_one]
  exact Function.bijective_id

/-- Iterate the linear map obtained by fixing the last tensor factor. -/
def tensorPowSection (s : Γ(L, U)) : (n : ℕ) → Γ(L.tensorPow n, U) :=
  Nat.rec (motive := fun n => Γ(L.tensorPow n, U)) (unitSection U)
    (fun n => (tensorSectionsBilin (L.tensorPow n) L U).flip s)

@[simp] lemma tensorPowSection_zero (s : Γ(L, U)) : tensorPowSection s 0 = unitSection U := rfl

lemma tensorPowSection_succ (s : Γ(L, U)) (n : ℕ) :
    tensorPowSection s (n + 1) = tensorSections (L := L.tensorPow n) (M := L) (tensorPowSection s n)
        s := rfl

lemma tensorPowSection_one (s : Γ(L, U)) :
    tensorPowSection s 1 = tensorSections (L := 𝟙_ X.Modules) (M := L) (unitSection U) s := rfl

lemma map_tensorPowSection {V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) (n : ℕ) :
    (L.tensorPow n).presheaf.map i.op (tensorPowSection s n) =
      tensorPowSection (L.presheaf.map i.op s) n := by
  induction n with
  | zero => exact map_unitSection i
  | succ n ih =>
    change (L.tensorPow n ⊗ L).presheaf.map i.op (tensorSections (tensorPowSection s n) s) = _
    rw [map_tensorSections, ih, tensorPowSection_succ]

end Pow

variable {U : X.Opens}

lemma isFrameOn_unitSection (V : X.Opens) : IsFrameOn (unitSection U) V := by
  intro W h _
  rw [map_unitSection]
  exact smul_unitSection_bijective

end AlgebraicGeometry.Scheme.Modules

end
