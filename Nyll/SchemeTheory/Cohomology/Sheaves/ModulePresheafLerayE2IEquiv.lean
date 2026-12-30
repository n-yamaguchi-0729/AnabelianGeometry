/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafLerayDoubleComplex
public import Mathlib.LinearAlgebra.Isomorphisms
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex

import Nyll.SchemeTheory.HomologicalAlgebra.LinearCochainEquiv
import Mathlib.Tactic.Choose

/-! # The second Leray page via the quotient maps on the vertical cycles -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.OModulePresheaf

namespace Leray

noncomputable section

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
variable (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover)

local notation "D" => LerayDblCpx p πZ K K'

/-- Evaluating a vertical cycle at a base intersection gives a relative cycle. -/
private def evaluateCycle (a b : ℕ) (σ : K.Idx a) :
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker ((D).dV a b) →ₗ[R] LinearMap.ker (relAltd p πZ K' (K.inter σ) b) :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (LinearMap.proj σ ∘ₗ (biC_uncurry p πZ K K' a b).toLinearMap).restrict fun x hx =>
    show _ = 0 from funext fun τ => congrFun (show (D).dV a b x = 0 from hx) (σ, τ)

private def projectCycles (a b : ℕ) :
    LinearMap.ker ((D).dV a b) →ₗ[R] (relHPresheaf p πZ K' b).cochain K a :=
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun σ => (relAltHB p πZ K' (K.inter σ) b).mkQ ∘ₗ evaluateCycle p πZ K K' a b σ

private theorem projectCycles_surjective (a b : ℕ) :
    Function.Surjective (projectCycles p πZ K K' a b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro y
  choose z hz using fun σ : K.Idx a => (relAltHB p πZ K' (K.inter σ) b).mkQ_surjective (y σ)
  refine ⟨⟨fun t => (z t.1).val t.2, LinearMap.mem_ker.mpr ?_⟩, funext hz⟩
  exact funext fun t => congrFun (LinearMap.mem_ker.mp (z t.1).property) t.2

private theorem projectCycles_kernel (a b : ℕ) :
    DoubleComplex.colB (D) a b = LinearMap.ker (projectCycles p πZ K K' a b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  ext x
  rw [LinearMap.mem_ker, funext_iff]
  change _ ↔ ∀ σ : K.Idx a, (Submodule.Quotient.mk (evaluateCycle p πZ K K' a b σ x) :
    relAltH p πZ K' (K.inter σ) b) = 0
  simp only [Submodule.Quotient.mk_eq_zero]
  cases b with
  | zero =>
    simp only [DoubleComplex.colB, relAltHB, Submodule.mem_bot]
    exact ⟨fun h σ => by rw [h, map_zero], fun h => Subtype.ext <| funext fun t =>
      congrFun (congrArg Subtype.val (h t.1)) t.2⟩
  | succ b =>
    simp only [DoubleComplex.colB, relAltHB, LinearCech.boundaries, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩ σ
      exact ⟨fun τ => y (σ, τ), funext fun τ => congrFun hy (σ, τ)⟩
    · intro h
      choose y hy using h
      exact ⟨fun t => y t.1 t.2, funext fun t => congrFun (hy t.1) t.2⟩

private def columnEquiv (a b : ℕ) :
    DoubleComplex.colH (D) a b ≃ₗ[R] (relHPresheaf p πZ K' b).cochain K a :=
  (Submodule.quotEquivOfEq _ _ (projectCycles_kernel p πZ K K' a b)).trans
    ((projectCycles p πZ K K' a b).quotKerEquivOfSurjective
      (projectCycles_surjective p πZ K K' a b))

private theorem columnEquiv_comm (b a : ℕ) (y : DoubleComplex.colH (D) a b) :
    columnEquiv p πZ K K' (a + 1) b (DoubleComplex.colHdH (D) a b y) =
      (relHPresheaf p πZ K' b).d K a (columnEquiv p πZ K K' a b y) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine Quotient.inductionOn y fun x => ?_
  let F := ker (columnDifferential p πZ K' b)
  let z : F.cochain K a := fun σ => evaluateCycle p πZ K K' a b σ x
  let Q (U : Z.Opens) := (relAltHB p πZ K' U b).mkQ
  refine Eq.trans ?_ (natural_d F (relHPresheaf p πZ K' b) K Q (fun _ _ => rfl) a z)
  have inc := natural_d F (columns p πZ K' b) K
    (fun U => (LinearMap.ker (relAltd p πZ K' U b)).subtype) (fun _ _ => rfl) a z
  funext σ
  let dx : LinearMap.ker ((D).dV (a + 1) b) :=
    ⟨(D).dH a b x.val, LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, (D).dHV_comm, LinearMap.comp_apply,
        LinearMap.mem_ker.mp x.property, map_zero]⟩
  change Q (K.inter σ) (evaluateCycle p πZ K K' (a + 1) b σ dx) = Q (K.inter σ) (F.d K a z σ)
  apply congrArg (Q (K.inter σ))
  exact Subtype.ext ((congrFun (horizontalColumns p πZ K K' a b x.val) σ).trans
    (congrFun inc σ).symm)

end

theorem nonempty_E2I_equiv
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    (∀ b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDblCpx p πZ K K') 0 b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).H0 K)) ∧
      ∀ a b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDblCpx p πZ K K') (a + 1) b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).HSucc K a) := by
  let d b := fun a => DoubleComplex.colHdH (LerayDblCpx p πZ K K') a b
  let δ b := (relHPresheaf p πZ K' b).d K
  let e b := fun a => columnEquiv p πZ K K' a b
  let cycles b := LinearEquiv.cochainKernelEquiv (d b) (δ b) (e b) (columnEquiv_comm p πZ K K' b)
  exact ⟨fun b => ⟨(Submodule.quotEquivOfEqBot _ rfl).trans (cycles b 0)⟩,
    fun a b => ⟨Submodule.Quotient.equiv _ _ (cycles b (a + 1))
      (LinearEquiv.cochain_map_boundaries (d b) (δ b) (e b) (columnEquiv_comm p πZ K K' b) a)⟩⟩

end Leray

end AlgebraicGeometry.OModulePresheaf
