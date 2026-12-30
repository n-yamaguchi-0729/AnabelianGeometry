/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Flat base change of the fixed algebra of a Kummer scaling -/

public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- Flat scalar extension commutes with the equalizer of algebra maps.
The forward isomorphism is induced by the literal inclusion before
scalar extension. In particular this applies to a scaling and the identity. -/
theorem exists_flatBaseChange_equalizerAlgEquiv
    (R S A B : Type u) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Module.Flat R S]
    (f g : A →ₐ[R] B) :
    let C := AlgHom.equalizer f g
    let f' := Algebra.TensorProduct.map (AlgHom.id S S) f
    let g' := Algebra.TensorProduct.map (AlgHom.id S S) g
    let Q := AlgHom.equalizer f' g'
    ∃ e : (S ⊗[R] C) ≃ₐ[S] Q, ∀ x,
      (e x : S ⊗[R] A) = Algebra.TensorProduct.map (AlgHom.id S S) C.val x := by
  intro C f' g' Q
  let i := C.val.toLinearMap
  let δ := f.toLinearMap - g.toLinearMap
  have hExact : Function.Exact i δ := by
    intro x
    change f x - g x = 0 ↔ ∃ y : C, (y : A) = x
    rw [sub_eq_zero]
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
  have hTensor := Module.Flat.lTensor_exact S hExact
  let inc := Algebra.TensorProduct.map (AlgHom.id S S) C.val
  have hδ (x : S ⊗[R] A) : δ.lTensor S x = f' x - g' x := by
    rw [LinearMap.lTensor_sub]
    rfl
  have hQ (x : S ⊗[R] A) : x ∈ Q ↔ ∃ y, inc y = x := by
    change f' x = g' x ↔ _
    rw [← sub_eq_zero, ← hδ]
    exact hTensor x
  let j := inc.codRestrict Q (fun x ↦ (hQ (inc x)).mpr ⟨x, rfl⟩)
  have hinj : Function.Injective inc :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) i Subtype.val_injective
  refine ⟨AlgEquiv.ofBijective j ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · intro x y hxy
    exact hinj (congrArg Subtype.val hxy)
  · intro x
    obtain ⟨y, hy⟩ := (hQ x.val).mp x.property
    exact ⟨y, Subtype.ext hy⟩

end EtaleFundamentalGroups.Kummer
