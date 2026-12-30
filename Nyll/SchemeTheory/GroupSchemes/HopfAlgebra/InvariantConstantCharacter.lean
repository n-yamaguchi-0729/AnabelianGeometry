/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.InvariantPointDescent
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.FiniteGroupFunctions
public import Mathlib.RingTheory.Bialgebra.Hom

/-! # Descent of characters of étale group-valued points -/

@[expose] public section

open scoped TensorProduct FiniteGroupFunctions
open WithConv

namespace SchemeTheory.InvariantPointDescent

variable {k Ω A G : Type*} [Field k] [Field Ω] [CommRing A]
variable [Algebra k Ω] [Bialgebra k A] [Algebra.Etale k A] [Module.Finite k A]
variable [IsSepClosed Ω] [IsGalois k Ω] [Fintype G] [Monoid G]

local notation "T" => A →ₐ[k] Ω
local notation "F" => G → k

/-- A Galois-invariant character of the geometric points of a finite étale
bialgebra induces a bialgebra map from the actual constant target. -/
theorem exists_bialgebraPullback_of_invariant (χ : WithConv T →* G)
    (hχ : ∀ (σ : Ω ≃ₐ[k] Ω) (x : T), χ (toConv (σ.toAlgHom.comp x)) = χ (toConv x)) :
    ∃ g : F →ₐc[k] A, ∀ (a : F) (x : WithConv T),
      x ((g : F →ₐ[k] A) a) = algebraMap k Ω (a (χ x)) := by
  obtain ⟨g, hg⟩ := exists_pullback_of_invariant (fun x : T ↦ χ (toConv x)) hχ
  let ev : G →* WithConv (F →ₐ[k] Ω) := FiniteGroupFunctions.evalMonoidHom k G
  have hev (x : WithConv T) : toConv (x.ofConv.comp g) = ev (χ x) := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    exact hg a x.ofConv
  have hCounit : (Bialgebra.counitAlgHom k A).comp g = Bialgebra.counitAlgHom k F := by
    apply AlgHom.ext
    intro a
    apply (algebraMap k Ω).injective
    have h := DFunLike.congr_fun (congrArg WithConv.ofConv (hev 1)) a
    change (1 : WithConv T) (g a) = ev (χ 1) a at h
    rw [map_one, map_one, AlgHom.convOne_apply, AlgHom.convOne_apply] at h
    exact h
  have hComul : (Algebra.TensorProduct.map g g).comp (Bialgebra.comulAlgHom k F) =
      (Bialgebra.comulAlgHom k A).comp g := by
    apply AlgHom.ext
    intro a
    let : Algebra.Etale k (A ⊗[k] A) := Algebra.Etale.comp k A (A ⊗[k] A)
    apply ext_of_point_evaluations (k := k) (Ω := Ω) (A := A ⊗[k] A)
    intro t
    let x : T := t.comp Algebra.TensorProduct.includeLeft
    let y : T := t.comp Algebra.TensorProduct.includeRight
    have ht : Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _) = t := by
      apply Algebra.TensorProduct.ext
      · rw [Algebra.TensorProduct.lift_comp_includeLeft]
      · change (Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)).comp
          Algebra.TensorProduct.includeRight = y
        exact Algebra.TensorProduct.lift_comp_includeRight' x y _
    have hmap : (Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)).comp
        (Algebra.TensorProduct.map g g) =
          Algebra.TensorProduct.lift (x.comp g) (y.comp g) (fun _ _ ↦ Commute.all _ _) := by
      apply Algebra.TensorProduct.ext
      · rw [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
          ← AlgHom.comp_assoc, Algebra.TensorProduct.lift_comp_includeLeft,
          Algebra.TensorProduct.lift_comp_includeLeft]
      · change ((Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)).comp
          (Algebra.TensorProduct.map g g)).comp Algebra.TensorProduct.includeRight =
          (Algebra.TensorProduct.lift (x.comp g) (y.comp g) (fun _ _ ↦ Commute.all _ _)).comp
            Algebra.TensorProduct.includeRight
        rw [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeRight,
          ← AlgHom.comp_assoc, Algebra.TensorProduct.lift_comp_includeRight',
          Algebra.TensorProduct.lift_comp_includeRight']
    change t (Algebra.TensorProduct.map g g (Coalgebra.comul a)) = t (Coalgebra.comul (g a))
    calc
      _ = (toConv (x.comp g) * toConv (y.comp g)) a := by
        rw [← ht, ← AlgHom.comp_apply, hmap, AlgHom.convMul_apply]
      _ = ev (χ (toConv x * toConv y)) a := by
        rw [hev (toConv x), hev (toConv y), map_mul, map_mul]
      _ = (toConv x * toConv y) (g a) := by rw [← hev]; rfl
      _ = _ := by rw [AlgHom.convMul_apply, ht]
  exact ⟨BialgHom.ofAlgHom g hCounit hComul, fun a x ↦ hg a x.ofConv⟩

end SchemeTheory.InvariantPointDescent
