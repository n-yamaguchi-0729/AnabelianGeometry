/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.ProCGroups.Abelian.FinitePowerActionOpenKernel
public import Mathlib.FieldTheory.Galois.Profinite

/-! # A common finite coefficient field for the two geometric actions modulo N -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups.Abelian
open scoped Topology

namespace AnabelianGeometry.WeightFiltration

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) g)
  (n : ℕ)

local notation "A₁" => TopologicalAbelianization (Aut (fiber x))
local notation "A₂" => TopologicalAbelianization (Aut (fiber y))
local notation "P₁" => MonoidHom.range (powMonoidHom (α := A₁) n)
local notation "P₂" => MonoidHom.range (powMonoidHom (α := A₂) n)
local notation "q₁" => QuotientGroup.mk' P₁
local notation "q₂" => QuotientGroup.mk' P₂
local notation "ρ₁" => geometricAbelianGaloisAction k K X f x
local notation "ρ₂" => geometricAbelianGaloisAction k K Y g y

/-- A finite splitting field can be enlarged inside the given closure so that
its actual relative Galois group acts trivially modulo `n` on both curves.
The action is read on the original geometric fibres. -/
private theorem exists_finiteGaloisField_above_openSubgroupActions_modPower
    (D : FiniteGaloisIntermediateField k K) (U₁ U₂ : OpenSubgroup (K ≃ₐ[k] K))
    (h₁ : ∀ (σ : K ≃ₐ[k] K), σ ∈ U₁ → ∀ a : A₁, q₁ (ρ₁ σ a) = q₁ a)
    (h₂ : ∀ (σ : K ≃ₐ[k] K), σ ∈ U₂ → ∀ a : A₂, q₂ (ρ₂ σ a) = q₂ a) :
    ∃ E : FiniteGaloisIntermediateField k K, D ≤ E ∧
      ∀ σ : K ≃ₐ[E.toIntermediateField] K,
        (∀ a : A₁, q₁ (ρ₁ (σ.restrictScalars k) a) = q₁ a) ∧
        (∀ a : A₂, q₂ (ρ₂ (σ.restrictScalars k) a) = q₂ a) := by
  let U := U₁ ⊓ U₂
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois
    (k := k) (K := K) (U : Set (K ≃ₐ[k] K))).mp (U.isOpen.mem_nhds U.one_mem)
  let E := D ⊔ L
  have hLE : L.toIntermediateField ≤ E.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff L E).mp le_sup_right
  refine ⟨E, le_sup_left, ?_⟩
  intro σ
  have hfix : σ.restrictScalars k ∈ E.toIntermediateField.fixingSubgroup :=
    (E.toIntermediateField.fixingSubgroupEquiv.symm σ).property
  have hLfix : σ.restrictScalars k ∈ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le hLE hfix
  have hu : σ.restrictScalars k ∈ U₁ ∧ σ.restrictScalars k ∈ U₂ := hL hLfix
  obtain ⟨hu₁, hu₂⟩ := hu
  exact ⟨h₁ _ hu₁, h₂ _ hu₂⟩

/-- Over one finite Galois enlargement of the splitting field, both original
geometric abelian actions are trivial modulo the chosen power. -/
theorem exists_finiteGaloisField_above_trivial_geometricAbelianActions_modPower
    [Finite (A₁ ⧸ P₁)] [Finite (A₂ ⧸ P₂)] (D : FiniteGaloisIntermediateField k K) :
    ∃ E : FiniteGaloisIntermediateField k K, D ≤ E ∧
      ∀ σ : K ≃ₐ[E.toIntermediateField] K,
        (∀ a : A₁, q₁ (ρ₁ (σ.restrictScalars k) a) = q₁ a) ∧
        (∀ a : A₂, q₂ (ρ₂ (σ.restrictScalars k) a) = q₂ a) := by
  have h₁ (a : A₁) : Continuous fun σ : K ≃ₐ[k] K => ρ₁ σ a := by
    have h : Continuous (fun σ : K ≃ₐ[k] K => (σ, a)) :=
      continuous_id.prodMk continuous_const
    have hc := (continuous_geometricAbelianGaloisAction_joint k K X f x).comp h
    exact hc
  have h₂ (a : A₂) : Continuous fun σ : K ≃ₐ[k] K => ρ₂ σ a := by
    have h : Continuous (fun σ : K ≃ₐ[k] K => (σ, a)) :=
      continuous_id.prodMk continuous_const
    have hc := (continuous_geometricAbelianGaloisAction_joint k K Y g y).comp h
    exact hc
  obtain ⟨U₁, hu₁⟩ := exists_openSubgroup_fixing_powerQuotient n ρ₁ h₁
  obtain ⟨U₂, hu₂⟩ := exists_openSubgroup_fixing_powerQuotient n ρ₂ h₂
  exact exists_finiteGaloisField_above_openSubgroupActions_modPower k K f g x y n D U₁ U₂ hu₁ hu₂

end AnabelianGeometry.WeightFiltration
