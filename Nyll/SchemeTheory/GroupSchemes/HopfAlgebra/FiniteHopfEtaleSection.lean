/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.RationalPointEvaluation
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Subalgebras
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # Étale quotients of finite Hopf algebras over an algebraically closed field -/

@[expose] public section

noncomputable section

open WithConv
open scoped TensorProduct FiniteGroupFunctions

universe u

namespace HopfAlgebra

private theorem isNilpotent_ker_of_points_factor
    {k B C : Type u} [Field k] [IsAlgClosed k]
    [CommRing B] [HopfAlgebra k B] [Module.Finite k B]
    [CommRing C] [Algebra k C]
    (q : B →ₐ[k] C) (h : ∀ x : B →ₐ[k] k, ∃ y : C →ₐ[k] k, y.comp q = x) :
    IsNilpotent (RingHom.ker q.toRingHom) := by
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have hle : RingHom.ker q.toRingHom ≤ nilradical B := by
    intro a ha
    change q a = 0 at ha
    rw [mem_nilradical, nilpotent_iff_mem_prime]
    intro P hp
    have : P.IsPrime := hp
    obtain ⟨x, hx⟩ :=
      SchemeTheory.HopfSubalgebras.ReducedCase.Translations.exists_algHom_ker_eq (k := k) P
    obtain ⟨y, hy⟩ := h x
    rw [← hx]
    change x a = 0
    rw [← hy]
    change y (q a) = 0
    rw [ha, map_zero]
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical B
  refine ⟨n, le_antisymm ?_ bot_le⟩
  rw [← hn]
  exact Ideal.pow_right_mono hle n

section ClosedFiber

variable (k B : Type u) [Field k] [CommRing B] [HopfAlgebra k B]

local notation "H" => WithConv (B →ₐ[k] k)
local notation "E" => H → k

private theorem rationalEvaluationTensor_points_factor
    (q : B →ₐ[k] E) (hq : ∀ (a : B) (x : H), q a x = x a)
    (z : (B ⊗[k] B) →ₐ[k] k) :
    ∃ w : (E ⊗[k] E) →ₐ[k] k, w.comp (Algebra.TensorProduct.map q q) = z := by
  let x : H := toConv (z.comp (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B))
  let y : H := toConv (z.comp (Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B))
  let w := Algebra.TensorProduct.lift (Pi.evalAlgHom k (fun _ : H => k) x)
    (Pi.evalAlgHom k (fun _ : H => k) y) (fun _ _ => Commute.all _ _)
  refine ⟨w, ?_⟩
  apply AlgHom.ext
  intro a
  change w (Algebra.TensorProduct.map q q a) = z a
  induction a using TensorProduct.inductionOn with
  | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul]
      change (q a x) * (q b y) = z (a ⊗ₜ[k] b)
      rw [hq, hq]
      change z (a ⊗ₜ[k] (1 : B)) * z ((1 : B) ⊗ₜ[k] b) = z (a ⊗ₜ[k] b)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

variable [IsAlgClosed k] [Module.Finite k B] [Fintype (WithConv (B →ₐ[k] k))]

local instance constantFunctionsCoalgebraStruct : CoalgebraStruct k E :=
  (FiniteGroupFunctions.instBialgebra k H).toCoalgebraStruct

/-- The finite constant quotient of a finite affine group scheme over an
algebraically closed field, with its actual labels at all geometric points. -/
theorem exists_bialgHom_rationalPointEvaluation_section :
    ∃ s : E →ₐc[k] B, ∀ f : E, HopfAlgebra.rationalPointEvaluation k B (s f) = f := by
  let q := HopfAlgebra.rationalPointEvaluationBialgHom k B (inferInstance : Fintype H)
  have hq_apply (a : B) (x : H) : q a x = x a := rfl
  have hsurj : Function.Surjective q.toAlgHom := HopfAlgebra.rationalPointEvaluation_surjective k B
  have hnil : IsNilpotent (RingHom.ker q.toAlgHom.toRingHom) := by
    apply isNilpotent_ker_of_points_factor
    intro x
    exact ⟨Pi.evalAlgHom k (fun _ : H => k) (toConv x), rfl⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k E) q.toAlgHom hsurj hnil
  have hs (x : E) : q (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k E) q.toAlgHom hsurj hnil x
  have hε : (Bialgebra.counitAlgHom k B).comp s = Bialgebra.counitAlgHom k E := by
    apply AlgHom.ext
    intro x
    have h := AlgHom.congr_fun (BialgHom.counitAlgHom_comp q) (s x)
    change Coalgebra.counit (R := k) (q (s x)) = Coalgebra.counit (R := k) (s x) at h
    rw [hs] at h
    exact h.symm
  have hΔ : (Algebra.TensorProduct.map s s).comp (Bialgebra.comulAlgHom k E) =
      (Bialgebra.comulAlgHom k B).comp s := by
    let q₂ := Algebra.TensorProduct.map q.toAlgHom q.toAlgHom
    have hnil₂ : IsNilpotent (RingHom.ker q₂.toRingHom) :=
      isNilpotent_ker_of_points_factor q₂ (rationalEvaluationTensor_points_factor k B _ hq_apply)
    apply Algebra.FormallyUnramified.lift_unique' q₂ hnil₂
    have hs₂ (z : E ⊗[k] E) : q₂ (Algebra.TensorProduct.map s s z) = z := by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
          change Algebra.TensorProduct.map q.toAlgHom q.toAlgHom
            (Algebra.TensorProduct.map s s (a ⊗ₜ[k] b)) = a ⊗ₜ[k] b
          rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
          change q (s a) ⊗ₜ[k] q (s b) = a ⊗ₜ[k] b
          rw [hs, hs]
      | add a b ha hb => simp only [map_add, ha, hb]
    apply AlgHom.ext
    intro x
    change q₂ (Algebra.TensorProduct.map s s (Coalgebra.comul (R := k) x)) =
      q₂ (Coalgebra.comul (R := k) (s x))
    rw [hs₂]
    have h := AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom q) (s x)
    change q₂ (Coalgebra.comul (R := k) (s x)) = Coalgebra.comul (R := k) (q (s x)) at h
    rw [hs] at h
    exact h.symm
  exact ⟨BialgHom.ofAlgHom s hε hΔ, hs⟩

end ClosedFiber

end HopfAlgebra
