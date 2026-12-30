/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ext
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
import StacksFrontier.RingTheory.Module.DirectLimit.FinitePresentation

/-! # Eventual equality of algebra maps

Use the Stacks colimit criterion for tensors to compare two representatives
at a later stage. A single upper bound works on any finite generating set.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit

open scoped TensorProduct

universe u₀ u v w w₁ w₂

namespace AlgHomSpreadUnique

open TensorProduct

variable {R₀ : Type u₀} [CommRing R₀]
  {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type v} [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
  (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
  {R : Type w} [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
  (hR : StagePresentation (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))

/-- Coefficient map into the union. -/
abbrev toR (i : ι) : G i →ₐ[R₀] R := IsScalarTower.toAlgHom R₀ (G i) R

section Tensor

variable (B : Type w₂) [CommRing B] [Algebra R₀ B]

/-- Extension of a coefficient map by the identity. -/
abbrev mapT (i : ι) : G i ⊗[R₀] B →ₐ[R₀] R ⊗[R₀] B :=
  Algebra.TensorProduct.map (toR i) (AlgHom.id R₀ B)

/-- Change the stage in the first factor. -/
abbrev stepT {i j : ι} (hij : i ≤ j) : G i ⊗[R₀] B →ₐ[R₀] G j ⊗[R₀] B :=
  Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B)

omit [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] in
theorem mapT_eq_rTensor (i : ι) (x : G i ⊗[R₀] B) :
    mapT (R := R) B i x = (toR (G := G) (R₀ := R₀) (R := R) i).toLinearMap.rTensor B x := by
  have e : (mapT (R₀ := R₀) (G := G) (R := R) B i).toLinearMap =
      (toR (G := G) (R₀ := R₀) (R := R) i).toLinearMap.rTensor B :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun e x

omit [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
theorem stepT_eq_rTensor {i j : ι} (hij : i ≤ j) (x : G i ⊗[R₀] B) :
    stepT f B hij x = (f i j hij).toLinearMap.rTensor B x := by
  have e : (stepT f B hij).toLinearMap = (f i j hij).toLinearMap.rTensor B :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun e x

include hR in
omit [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem G fun i j h => ⇑(f i j h)] in
theorem mapT_stepT {i j : ι} (hij : i ≤ j) (x : G i ⊗[R₀] B) :
    mapT (R := R) B j (stepT f B hij x) = mapT B i x := by
  have e : (toR (R₀ := R₀) (R := R) j).comp (f i j hij) = toR i :=
    AlgHom.ext (hR.commutes i j hij)
  unfold mapT stepT
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, e, AlgHom.id_comp]

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem stepT_stepT {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : G i ⊗[R₀] B) :
    stepT f B hjk (stepT f B hij x) = stepT f B (hij.trans hjk) x := by
  have e : (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk) :=
    AlgHom.ext (DirectedSystem.map_map (f := fun i j h => ⇑(f i j h)) hij hjk)
  unfold stepT
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, e, AlgHom.id_comp]

open Stacks.FinitePresentation.ColimitDescent

include hR in
private theorem tensorColimit :
    IsModuleColimit (fun i j h => f i j h) (toR (R₀ := R₀) (R := R)) B := by
  refine Stacks.ColimitPresentation.FPModules.isModuleColimit f hR.commutes hR.covers ?_ B
  intro i x e
  obtain ⟨j, a, eq⟩ := hR.detects i x 0 (e.trans (map_zero _).symm)
  exact ⟨j, a, eq.trans (map_zero (f i j a))⟩

include hR in
theorem exists_mapT_eq (z : R ⊗[R₀] B) : ∃ (i : ι) (x : G i ⊗[R₀] B), mapT B i x = z := by
  simp only [mapT_eq_rTensor]
  exact (tensorColimit f hR B).jointly_surjective z

include hR in
theorem equalize {i : ι} (x y : G i ⊗[R₀] B)
    (e : mapT (R := R) B i x = mapT B i y) :
    ∃ j, ∃ a : i ≤ j, stepT f B a x = stepT f B a y := by
  simp only [mapT_eq_rTensor] at e
  simp only [stepT_eq_rTensor]
  exact (tensorColimit f hR B).exists_eq_of_canonMod_eq i x y e

theorem upper {K : Type*} [Finite K] (idx : K → ι) : ∃ j, ∀ k, idx k ≤ j := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨j, h⟩ := Finset.exists_le (Finset.univ.image idx)
  exact ⟨j, fun k => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩

include hR in
theorem exists_common_lift {n : ℕ} (b : Fin n → R ⊗[R₀] B) :
    ∃ (i : ι) (y : Fin n → G i ⊗[R₀] B), ∀ k, mapT B i (y k) = b k := by
  choose stage values h using fun k => exists_mapT_eq f hR B (b k)
  obtain ⟨j, le⟩ := upper stage
  exact ⟨j, fun k => stepT f B (le k) (values k),
    fun k => (mapT_stepT f hR B (le k) _).trans (h k)⟩

include hR in
theorem equalize_many {i : ι} {K : Type*} [Finite K]
    (x y : K → G i ⊗[R₀] B) (e : ∀ k, mapT (R := R) B i (x k) = mapT B i (y k)) :
    ∃ j, ∃ a : i ≤ j, ∀ k, stepT f B a (x k) = stepT f B a (y k) := by
  choose stage le agree using fun k => equalize f hR B _ _ (e k)
  obtain ⟨t, ht⟩ := upper stage
  obtain ⟨j, a, b⟩ := _root_.exists_ge_ge i t
  refine ⟨j, a, fun k => ?_⟩
  have h := congrArg (stepT f B ((ht k).trans b)) (agree k)
  rw [stepT_stepT, stepT_stepT] at h
  exact h

include hR in
theorem exists_common_kill {i : ι} {m : ℕ} (x : Fin m → G i ⊗[R₀] B) (hx : ∀ l, mapT (R := R) B i
  (x l) = 0) :
    ∃ (j : ι) (hij : i ≤ j), ∀ l, stepT f B hij (x l) = 0 := by
  obtain ⟨j, a, e⟩ := equalize_many f hR B x (fun _ => 0)
    (fun l => (hx l).trans (map_zero _).symm)
  exact ⟨j, a, fun l => (e l).trans (map_zero _)⟩

end Tensor

end AlgHomSpreadUnique

open AlgHomSpreadUnique

theorem _root_.Algebra.exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : StagePresentation (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FiniteType R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    {i : ι} (φ₁ φ₂ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B)
    (h : ∀ x : G i ⊗[R₀] A,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₁ x) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₂ x)) :
    ∃ (j : ι) (hij : i ≤ j), ∀ x : G i ⊗[R₀] A,
      Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B) (φ₁ x) =
        Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B) (φ₂ x) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R₀) (A := A)
  let gen (k : s) := (1 : G i) ⊗ₜ[R₀] k.val
  obtain ⟨j, a, eq⟩ := equalize_many f hR B (fun k => φ₁ (gen k)) (fun k => φ₂ (gen k))
    (fun k => h (gen k))
  let u := (stepT f B a).comp (φ₁.restrictScalars R₀)
  let v := (stepT f B a).comp (φ₂.restrictScalars R₀)
  refine ⟨j, a, ?_⟩
  suffices u = v from fun x => AlgHom.congr_fun this x
  apply Algebra.TensorProduct.ext
  · refine AlgHom.ext fun r => ?_
    exact congrArg (stepT f B a) ((φ₁.commutes r).trans (φ₂.commutes r).symm)
  · apply AlgHom.ext_of_adjoin_eq_top hs
    exact fun k hk => eq ⟨k, hk⟩

end Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
