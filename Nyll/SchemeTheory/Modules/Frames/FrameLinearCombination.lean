/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.Push

import Nyll.SchemeTheory.Modules.Frames.Frames
import Mathlib.RingTheory.LocalRing.Basic

/-! # Coordinates of a generating linear combination

Use the trivialization supplied by the sum itself. Its coordinate is one,
so a summand has invertible coordinate at the chosen point.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_exists_frame_of_frame_sum_smul

namespace FrameSumSol

variable {X : Scheme.{u}} (M : X.Modules)

/-- Restrict a section to a smaller open. -/
noncomputable abbrev res (m : Γ(M, ⊤)) (W : X.Opens) : Γ(M, W) :=
  M.presheaf.map (homOfLE le_top).op m

theorem res_map (m : Γ(M, ⊤)) {W W' : X.Opens} (i : W' ⟶ W) :
    M.presheaf.map i.op (res M m W) = res M m W' :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE (le_top : W ≤ ⊤)).op i.op m).symm

theorem smul_res (m : Γ(M, ⊤)) {W W' : X.Opens} (i : W' ⟶ W) (g : Γ(X, W)) :
    M.presheaf.map i.op (g • res M m W) = X.presheaf.map i.op g • res M m W' :=
  (M.map_smul i g (res M m W)).trans (congrArg (X.presheaf.map i.op g • ·) (res_map M m i))

private theorem shrink {U : X.Opens} (e : Stacks.SheafDescent.Trivialization X.presheaf M.val U)
    (s : Γ(M, ⊤)) (x : X) (hx : x ∈ U)
    (hu : IsUnit (X.presheaf.germ U x hx (e.θ U (𝟙 U) (res M s U)))) :
    ∃ V : X.Opens, x ∈ V ∧ Scheme.Modules.IsFrameOn s V := by
  obtain ⟨V, i, hV, unit⟩ := RingedSpace.isUnit_res_of_isUnit_germ X.toRingedSpace U _ x hx hu
  refine ⟨V, hV, ?_⟩
  intro W _ k
  let j := homOfLE k
  let c : Γ(M, W) ≃ₗ[Γ(X, W)] Γ(X, W) := e.θ W ((j ≫ i) ≫ 𝟙 U)
  have hc : IsUnit (c (res M s W)) := by
    have hn := e.θ_naturality (𝟙 U) (j ≫ i) (res M s U)
    change e.θ W ((j ≫ i) ≫ 𝟙 U) (M.presheaf.map (j ≫ i).op (res M s U)) =
      X.presheaf.map (j ≫ i).op (e.θ U (𝟙 U) (res M s U)) at hn
    rw [res_map, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hn
    change IsUnit (e.θ W ((j ≫ i) ≫ 𝟙 U) (res M s W))
    rw [hn]
    exact unit.map (X.presheaf.map j.op).hom
  have factor : (fun a : Γ(X, W) => a • res M s W) =
      c.symm ∘ (fun a : Γ(X, W) => a * c (res M s W)) := by
    funext a
    exact (show c.symm (a • c (res M s W)) = a • res M s W by
      rw [map_smul, LinearEquiv.symm_apply_apply]).symm
  change Function.Bijective (fun a : Γ(X, W) => a • res M s W)
  rw [factor]
  exact c.symm.bijective.comp (IsUnit.isUnit_iff_mulRight_bijective.mp hc)

theorem main {ι : Type*} [Fintype ι] (a : ι → Γ(X, ⊤)) (t : ι → Γ(M, ⊤)) (x : X)
    (h : ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective fun g : Γ(X, V) => g • res M (∑ j, a j • t j) V) :
    ∃ (j : ι) (U : X.Opens), x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective fun g : Γ(X, V) => g • res M (t j) V := by
  obtain ⟨U, hx, h⟩ := h
  have frame : Scheme.Modules.IsFrameOn (∑ j, a j • t j) U := fun W _ k => h W k
  let e := frame.toTrivialization (W := U) le_top le_rfl
  let c : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(X, U) := e.θ U (𝟙 U)
  let r := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  have one : c (res M (∑ j, a j • t j) U) = 1 := by
    apply c.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (one_smul Γ(X, U) _).symm
  have coords : (∑ j, r (a j) * c (res M (t j) U)) = 1 := by
    simpa only [res, map_sum, Scheme.Modules.map_smul, map_smul, smul_eq_mul, r] using one
  have unit : IsUnit (X.presheaf.germ U x hx (∑ j, r (a j) * c (res M (t j) U))) := by
    rw [coords, map_one]
    exact isUnit_one
  rw [map_sum] at unit
  obtain ⟨j, _, hj⟩ := IsLocalRing.exists_of_isUnit_sum unit
  rw [map_mul] at hj
  obtain ⟨V, hV, hv⟩ := shrink M e (t j) x hx (isUnit_of_mul_isUnit_right hj)
  exact ⟨j, V, hV, fun _ i => hv le_top i⟩

end FrameSumSol

theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_frame_of_frame_sum_smul
    {X : Scheme.{u}} (M : X.Modules) {ι : Type*} [Fintype ι] (a : ι → Γ(X, ⊤)) (t : ι → Γ(M, ⊤)) (x
      : X)
    (h : ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (∑ j,
        a j • t j) : Γ(M, V))) :
    ∃ (j : ι) (U : X.Opens), x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (t j)
        : Γ(M, V)) :=
  FrameSumSol.main M a t x h
end AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_exists_frame_of_frame_sum_smul
