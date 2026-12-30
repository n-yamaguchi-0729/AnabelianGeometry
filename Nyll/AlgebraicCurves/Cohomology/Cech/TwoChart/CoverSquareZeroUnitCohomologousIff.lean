/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod

public import StacksFrontier.Algebra.TrivSqZeroExtKernel
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Two-chart units in a split square-zero thickening

Every change of frame is a scalar times a principal unit. The scalar
parts cancel on the overlap. The remaining additive relation is precisely
the image of the tensor of the Čech differential.
-/

@[expose] public noncomputable section

open scoped TensorProduct
universe u

namespace TwoChartCech
namespace SquareZero

variable (K V B : Type u) [Field K] [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V] [CommRing B] [Algebra K B]

/-- Augmentation after extending the coefficients. -/
def red : TrivSqZeroExt K V ⊗[K] B →ₐ[K] B :=
  Algebra.TensorProduct.lift ((Algebra.ofId K B).comp (TrivSqZeroExt.fstHom K K V))
    (AlgHom.id K B) (fun _ _ => Commute.all _ _)

/-- The tangent coordinate, with the section ring on the left. -/
def σ : TrivSqZeroExt K V ⊗[K] B →ₗ[K] B ⊗[K] V :=
  (TrivSqZeroExt.sndHom K V).lTensor B ∘ₗ
    (TensorProduct.comm K (TrivSqZeroExt K V) B).toLinearMap

/-- Embed the tangent space in the square-zero extension. -/
def tangent : B ⊗[K] V →ₗ[K] TrivSqZeroExt K V ⊗[K] B :=
  (TensorProduct.comm K B _).toLinearMap ∘ₗ (TrivSqZeroExt.inrHom K V).lTensor B

variable {K V B}

theorem red_tmul (a : TrivSqZeroExt K V) (b : B) : red K V B (a ⊗ₜ b) = a.fst • b :=
  by
    unfold red
    rw [Algebra.TensorProduct.lift_tmul]
    exact (Algebra.smul_def a.fst b).symm

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
theorem σ_tmul (a : TrivSqZeroExt K V) (b : B) : σ K V B (a ⊗ₜ b) = b ⊗ₜ a.snd := by
  rw [σ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    LinearMap.lTensor_tmul, TrivSqZeroExt.sndHom_apply]

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
theorem tangent_tmul (b : B) (v : V) :
    tangent K V B (b ⊗ₜ v) = TrivSqZeroExt.inr v ⊗ₜ b := by
  simp only [tangent, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.comm_tmul, TrivSqZeroExt.inrHom_apply]

local notation "ι" => Algebra.TensorProduct.includeRight

theorem split (z : TrivSqZeroExt K V ⊗[K] B) :
    tangent K V B (σ K V B z) = z - ι (red K V B z) := by
  let c : B →ₐ[K] TrivSqZeroExt K V ⊗[K] B := ι
  suffices h : tangent K V B ∘ₗ σ K V B = LinearMap.id - (c.toLinearMap ∘ₗ (red K V B).toLinearMap)
    from DFunLike.congr_fun h z
  refine TensorProduct.ext' fun a b => ?_
  change tangent K V B (σ K V B (a ⊗ₜ b)) = a ⊗ₜ b - c (red K V B (a ⊗ₜ b))
  rw [σ_tmul, tangent_tmul, red_tmul, map_smul]
  unfold c
  rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul',
    ← TensorProduct.sub_tmul, Algebra.smul_def, mul_one, TrivSqZeroExt.algebraMap_eq_inl]
  exact congrArg (fun u => u ⊗ₜ[K] b)
    (eq_sub_iff_add_eq'.mpr (TrivSqZeroExt.inl_fst_add_inr_snd_eq a))

/-- Add the identity to the infinitesimal term. -/
def principal (w : B ⊗[K] V) : TrivSqZeroExt K V ⊗[K] B := 1 + tangent K V B w

theorem coords (w : B ⊗[K] V) :
    red K V B (principal w) = 1 ∧ σ K V B (principal w) = w := by
  have left : (red K V B).toLinearMap ∘ₗ tangent K V B = 0 := by
    refine TensorProduct.ext' fun b v => ?_
    change red K V B (tangent K V B (b ⊗ₜ v)) = 0
    rw [tangent_tmul, red_tmul, TrivSqZeroExt.fst_inr, zero_smul]
  have right : σ K V B ∘ₗ tangent K V B = LinearMap.id := by
    refine TensorProduct.ext' fun b v => ?_
    rw [LinearMap.comp_apply, tangent_tmul, σ_tmul, TrivSqZeroExt.snd_inr, LinearMap.id_apply]
  have one : σ K V B 1 = 0 := by
    rw [Algebra.TensorProduct.one_def, σ_tmul, TrivSqZeroExt.snd_one, TensorProduct.tmul_zero]
  unfold principal
  rw [map_add, map_one, map_add, one, zero_add]
  exact ⟨(congrArg (1 + ·) (show red K V B (tangent K V B w) = 0 from
    DFunLike.congr_fun left w)).trans (add_zero _), DFunLike.congr_fun right w⟩

theorem recover {z : TrivSqZeroExt K V ⊗[K] B} (h : red K V B z = 1) :
    principal (σ K V B z) = z := by
  rw [principal, split, h, map_one, add_comm, sub_add_cancel]

theorem principal_add (w z : B ⊗[K] V) : principal (w + z) = principal w * principal z := by
  have nil : tangent K V B w * tangent K V B z = 0 := by
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, add_mul, hx, hy, add_zero]
    | tmul b v =>
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => rw [map_add, mul_add, hx, hy, add_zero]
      | tmul c u =>
        rw [tangent_tmul, tangent_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          TrivSqZeroExt.inr_mul_inr, TensorProduct.zero_tmul]
  simp only [principal, map_add, add_mul, mul_add, one_mul, mul_one, nil, add_zero]
  abel

/-- The unit determined by an infinitesimal term. -/
def liftUnit (w : B ⊗[K] V) : (TrivSqZeroExt K V ⊗[K] B)ˣ :=
  Units.mkOfMulEqOne (principal w) (principal (-w)) (by
    rw [← principal_add, add_neg_cancel, principal, map_zero, add_zero])

theorem factorUnit (a : (TrivSqZeroExt K V ⊗[K] B)ˣ) :
    ∃ w : B ⊗[K] V, a.val = ι (red K V B a.val) * principal w := by
  let u := a.val * Algebra.TensorProduct.includeRight (R := K) (A := TrivSqZeroExt K V)
    (red K V B (a⁻¹).val)
  have section_ (b : B) : red K V B (ι b) = b := by
    rw [Algebra.TensorProduct.includeRight_apply, red_tmul, TrivSqZeroExt.fst_one, one_smul]
  have hu : red K V B u = 1 := by
    unfold u
    rw [map_mul, section_, ← map_mul, Units.mul_inv, map_one]
  refine ⟨σ K V B u, ?_⟩
  rw [recover hu]
  unfold u
  rw [mul_left_comm, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, mul_one]

variable {C : Type u} [CommRing C] [Algebra K C]

theorem principal_map (r : B →ₐ[K] C) (w : B ⊗[K] V) :
    Algebra.TensorProduct.map (AlgHom.id K (TrivSqZeroExt K V)) r (principal w) =
      principal (r.toLinearMap.rTensor V w) := by
  let f := Algebra.TensorProduct.map (AlgHom.id K (TrivSqZeroExt K V)) r
  have natural : f.toLinearMap ∘ₗ tangent K V B = tangent K V C ∘ₗ r.toLinearMap.rTensor V := by
    refine TensorProduct.ext' fun b v => ?_
    simp only [f, LinearMap.comp_apply, AlgHom.toLinearMap_apply, tangent_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.rTensor_tmul]
  rw [principal, map_add, map_one, principal]
  exact congrArg (1 + ·) (show f (tangent K V B w) = _ from DFunLike.congr_fun natural w)

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
theorem boundary (U : Cover.{u, u} K) (a b : U.A01 ⊗[K] V) :
    (LinearMap.range U.structureSheaf.cechDiff).mkQ.rTensor V a =
      (LinearMap.range U.structureSheaf.cechDiff).mkQ.rTensor V b ↔
      ∃ x y, b = U.ρ0.toLinearMap.rTensor V x + a + U.ρ1.toLinearMap.rTensor V y := by
  let d := U.structureSheaf.cechDiff
  let p := TensorProduct.prodLeft K K U.A0 U.A1 V
  have formula (w : (U.A0 × U.A1) ⊗[K] V) : d.rTensor V w =
      U.ρ1.toLinearMap.rTensor V (p w).2 - U.ρ0.toLinearMap.rTensor V (p w).1 := by
    induction w using TensorProduct.inductionOn with
    | tmul t v =>
      unfold p d
      erw [TensorProduct.prodLeft_tmul, LinearMap.rTensor_tmul, Sections.cechDiff_apply]
      change ((1 : U.A01) * U.ρ1 t.2 - U.ρ0 t.1) ⊗ₜ[K] v =
        U.ρ1 t.2 ⊗ₜ[K] v - U.ρ0 t.1 ⊗ₜ[K] v
      rw [one_mul, TensorProduct.sub_tmul]
    | add u v hu hv =>
      simp only [map_add, hu, hv, Prod.fst_add, Prod.snd_add]
      abel
  have exactness := Module.Flat.rTensor_exact V (LinearMap.exact_map_mkQ_range d)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, exactness (b - a)]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨-(p w).1, (p w).2, ?_⟩
    rw [map_neg, ← sub_add_cancel b a, ← hw, formula]
    abel
  · rintro ⟨x, y, rfl⟩
    refine ⟨p.symm (-x, y), ?_⟩
    rw [formula, LinearEquiv.apply_symm_apply]
    simp only [map_neg]
    abel

end SquareZero

open SquareZero

theorem Cover.squareZeroUnit_cohomologous_iff_and_exists
    {K : Type u} [Field K] (𝒰 : TwoChartCech.Cover.{u, u} K)
    (V : Type u) [AddCommGroup V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] :
    (∀ t t' : (TrivSqZeroExt K V ⊗[K] 𝒰.A01)ˣ, red K V 𝒰.A01 t = 1 → red K V 𝒰.A01 t' = 1 →
      ((∃ (a0 : (TrivSqZeroExt K V ⊗[K] 𝒰.A0)ˣ) (a1 : (TrivSqZeroExt K V ⊗[K] 𝒰.A1)ˣ),
          (t' : TrivSqZeroExt K V ⊗[K] 𝒰.A01) =
            Algebra.TensorProduct.map (AlgHom.id K (TrivSqZeroExt K V)) 𝒰.ρ0 (a0 : TrivSqZeroExt
              K V ⊗[K] 𝒰.A0) *
              (t : TrivSqZeroExt K V ⊗[K] 𝒰.A01) *
            Algebra.TensorProduct.map (AlgHom.id K (TrivSqZeroExt K V)) 𝒰.ρ1
              ((↑a1⁻¹ : (TrivSqZeroExt K V ⊗[K] 𝒰.A1)ˣ) : TrivSqZeroExt K V ⊗[K] 𝒰.A1)) ↔
        (LinearMap.range 𝒰.structureSheaf.cechDiff).mkQ.rTensor V (σ K V 𝒰.A01 t) =
          (LinearMap.range 𝒰.structureSheaf.cechDiff).mkQ.rTensor V (σ K V 𝒰.A01 t'))) ∧
    (∀ y : 𝒰.structureSheaf.H1 ⊗[K] V, ∃ t : (TrivSqZeroExt K V ⊗[K] 𝒰.A01)ˣ,
      red K V 𝒰.A01 t = 1 ∧ (LinearMap.range 𝒰.structureSheaf.cechDiff).mkQ.rTensor V (σ K V
        𝒰.A01 t) = y) := by
  constructor
  · intro t t' ht ht'
    rw [boundary]
    constructor
    · rintro ⟨a, b, eq⟩
      obtain ⟨x, hx⟩ := factorUnit a
      obtain ⟨y, hy⟩ := factorUnit b⁻¹
      refine ⟨x, y, ?_⟩
      rw [hx, hy, map_mul, map_mul, principal_map, principal_map, ← recover ht] at eq
      have constants {B : Type u} [CommRing B] [Algebra K B] (r : B →ₐ[K] 𝒰.A01) (b : B) :
          Algebra.TensorProduct.map (AlgHom.id K (TrivSqZeroExt K V)) r
            (Algebra.TensorProduct.includeRight b) = Algebra.TensorProduct.includeRight (r b) := by
        rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply]
      rw [constants, constants] at eq
      have key {A : Type u} [CommRing A] (r s u v w : A) :
          r * u * v * (s * w) = r * s * (u * v * w) := by ring
      rw [key, ← principal_add, ← principal_add] at eq
      have hc := congrArg (red K V 𝒰.A01) eq
      rw [ht', map_mul, (coords _).1, mul_one] at hc
      rw [← map_mul] at eq
      have scalar (b : 𝒰.A01) :
          red K V 𝒰.A01 (Algebra.TensorProduct.includeRight b) = b := by
        rw [Algebra.TensorProduct.includeRight_apply, red_tmul, TrivSqZeroExt.fst_one, one_smul]
      rw [← map_mul, scalar] at hc
      rw [← hc, map_one, one_mul] at eq
      exact (congrArg (σ K V 𝒰.A01) eq).trans (coords _).2
    · rintro ⟨x, y, eq⟩
      refine ⟨liftUnit x, (liftUnit y)⁻¹, ?_⟩
      rw [inv_inv]
      change t'.val = Algebra.TensorProduct.map (AlgHom.id K (TrivSqZeroExt K V)) 𝒰.ρ0
        (principal x) * t.val *
          Algebra.TensorProduct.map (AlgHom.id K (TrivSqZeroExt K V)) 𝒰.ρ1 (principal y)
      rw [principal_map, principal_map, ← recover ht, ← principal_add, ← principal_add, ← eq,
        recover ht']
  · intro y
    obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective V
      (Submodule.mkQ_surjective (LinearMap.range 𝒰.structureSheaf.cechDiff)) y
    exact ⟨liftUnit w, (coords w).1, congrArg _ (coords w).2⟩

end TwoChartCech
