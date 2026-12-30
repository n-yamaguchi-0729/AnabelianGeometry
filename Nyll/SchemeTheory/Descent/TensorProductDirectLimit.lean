/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Order.DirectedInverseSystem
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
import Nyll.SchemeTheory.Descent.AlgebraTensorMapApplyEq

/-!
# Tensoring a directed system of algebras

Use the tensor colimit criterion for both lifting and eventual equality.
-/

@[expose] public section

open scoped TensorProduct
open AlgebraicCurves.Foundations.Algebra.Proofs
open Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit.AlgHomSpreadUnique

universe u v w

theorem Algebra.TensorProduct.isDirectLimit_map_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    (R₀ : Type v) [CommRing R₀]
    (G : ι → Type w) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : StagePresentation (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (B : Type w) [CommRing B] [Algebra R₀ B] :
    ∃ _ : DirectedSystem (fun i => G i ⊗[R₀] B)
        (fun i j h => ⇑(Algebra.TensorProduct.map (f i j h) (AlgHom.id R₀ B))),
      StagePresentation (fun i j h => ⇑(Algebra.TensorProduct.map (f i j h) (AlgHom.id R₀ B)))
        (fun i => ⇑(Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀
          B))) := by
  refine ⟨⟨?_, ?_⟩, fun i j h => mapT_stepT f hR B h,
    exists_mapT_eq f hR B, fun i => equalize f hR B (i := i)⟩
  · intro i x
    have self : f i i le_rfl = AlgHom.id R₀ (G i) :=
      AlgHom.ext fun y => DirectedSystem.map_self (f := fun i j h => ⇑(f i j h)) y
    change Algebra.TensorProduct.map (f i i le_rfl) (AlgHom.id R₀ B) x = x
    rw [self, Algebra.TensorProduct.map_id, AlgHom.id_apply]
  · intro i j k a b x
    exact stepT_stepT f B a b x
