/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Surjectivity after a finite type base change

The obstruction to lifting an element is its class in the tensor
product with the linear cokernel. Each vanishing class descends to a
finite stage. Taking the join of these stages for a set of algebra
generators suffices to descend surjectivity.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map

open TensorProduct

universe u

namespace SurjDescGC3

variable {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C] [Algebra R A]
  [Algebra R D] [Algebra R C]
  (φ : D →ₐ[R] C)

private theorem obstruction (T : Type u) [CommRing T] [Algebra R T] (c : C) :
    (1 : T) ⊗ₜ[R] c ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id T T) φ) ↔
      (1 : T) ⊗ₜ[R] (LinearMap.range φ.toLinearMap).mkQ c = 0 := by
  change (1 : T) ⊗ₜ[R] c ∈ LinearMap.range (φ.toLinearMap.lTensor T) ↔ _
  rw [LinearMap.lTensor_range, ← lTensor_mkQ, LinearMap.mem_ker, LinearMap.lTensor_tmul]

private theorem extend {U V : Subalgebra R A} (h : U ≤ V) (c : C)
    (hc : (1 : U) ⊗ₜ[R] c ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id U U) φ)) :
    (1 : V) ⊗ₜ[R] c ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id V V) φ) := by
  rw [obstruction] at hc ⊢
  simpa only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, map_zero] using
    congrArg ((Subalgebra.inclusion h).toLinearMap.rTensor
      (C ⧸ LinearMap.range φ.toLinearMap)) hc

theorem step (hA : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) φ))
    (T₀ : Subalgebra R A) (hT₀ : T₀.FG) (c : C) :
    ∃ (T : Subalgebra R A) (_ : T₀ ≤ T), T.FG ∧
      (1 : ↥T) ⊗ₜ[R] c ∈ Set.range (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ) := by
  let M := C ⧸ LinearMap.range φ.toLinearMap
  let x : M := (LinearMap.range φ.toLinearMap).mkQ c
  have vanishes : (1 : A) ⊗ₜ[R] x = 0 := (obstruction φ A c).mp (hA _)
  have eq : T₀.val.toLinearMap.rTensor M ((1 : T₀) ⊗ₜ[R] x) =
      T₀.val.toLinearMap.rTensor M 0 := by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, vanishes, map_zero]
  obtain ⟨T, le, fg, e⟩ := TensorProduct.Algebra.eq_of_fg_of_subtype_eq hT₀ eq
  refine ⟨T, le, fg, (obstruction φ T c).mpr ?_⟩
  simpa only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, map_zero] using e

omit [CommRing C] [Algebra R C] in
private theorem finiteJoin (U : C → Subalgebra R A) (fg : ∀ c, (U c).FG) (s : Finset C) :
    (s.sup U).FG := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact Subalgebra.fg_bot
  | @insert c t h ih =>
    rw [Finset.sup_insert]
    exact (fg c).sup ih

end SurjDescGC3

open SurjDescGC3 in
theorem _root_.Algebra.TensorProduct.exists_fg_subalgebra_surjective_map_of_surjective_map
    {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C] [Algebra R A] [Algebra R
      D] [Algebra R C]
    (φ : D →ₐ[R] C) (hφ : φ.toRingHom.FiniteType)
    (hA : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A A) φ)) (s : Finset A) :
    ∃ (T : Subalgebra R A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Function.Surjective (Algebra.TensorProduct.map (AlgHom.id ↥T ↥T) φ) := by
  classical
  let : Algebra D C := φ.toRingHom.toAlgebra
  obtain ⟨gens, generate⟩ := (show Algebra.FiniteType D C from hφ).out
  let seed := Algebra.adjoin R (s : Set A)
  have fg : seed.FG := Subalgebra.fg_adjoin_finset _
  choose U _ fgU hU using fun c => step φ hA seed fg c
  let T := seed ⊔ gens.sup U
  have small : T.FG := fg.sup (finiteJoin U fgU gens)
  refine ⟨T, small, fun _ ha => (show seed ≤ T from le_sup_left) (Algebra.subset_adjoin ha), ?_⟩
  let ψ := Algebra.TensorProduct.map (AlgHom.id T T) φ
  let j : C →ₐ[R] T ⊗[R] C := Algebra.TensorProduct.includeRight
  let P : Subalgebra D C :=
    { ψ.range.toSubring.comap j.toRingHom with
      algebraMap_mem' := fun d => by
        change (1 : T) ⊗ₜ[R] φ d ∈ Set.range ψ
        exact ⟨(1 : T) ⊗ₜ[R] d, by
          dsimp only [ψ]
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]⟩ }
  have all : ⊤ ≤ P := by
    rw [← generate]
    apply Algebra.adjoin_le
    intro c hc
    have le : U c ≤ T := (Finset.le_sup (f := U) hc).trans le_sup_right
    exact extend φ le c (hU c)
  apply (AlgHom.range_eq_top ψ).mp
  apply top_unique
  have univ : Algebra.adjoin R (Set.univ : Set C) = ⊤ :=
    top_unique fun c _ => Algebra.subset_adjoin (Set.mem_univ c)
  rw [← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := ↥T) _ univ]
  apply Algebra.adjoin_le
  rintro _ ⟨c, _, rfl⟩
  exact all (show c ∈ (⊤ : Subalgebra D C) from trivial)

end Algebra_TensorProduct_exists_fg_subalgebra_surjective_map_of_surjective_map
end AlgebraicCurves.Foundations.Algebra.Proofs
end ProofImplementation
