/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Conjugacy of points over an invariant ring

For a finite group of automorphisms over an infinite ground field, any
two field-valued points agreeing on the invariant ring lie in one orbit.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial

variable {A B F K : Type*} [CommRing A] [CommRing B] [Field F] [Algebra A B]
  (G : Type*) [Group G] [MulSemiringAction G B] [Finite G] [Algebra.IsInvariant A B G]

/-- Two points agreeing on the invariants give the same set of values
on the orbit of each individual element. -/
theorem exists_smul_value (f g : B →+* F)
    (h : f.comp (algebraMap A B) = g.comp (algebraMap A B)) (b : B) :
    ∃ σ : G, f (σ • b) = g b := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨p, hp⟩ := (mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts A B G b)
  have he : (MulSemiringAction.charpoly G b).map f =
      (MulSemiringAction.charpoly G b).map g := by
    rw [← hp, map_map, map_map, h]
  have hz : ((MulSemiringAction.charpoly G b).map f).eval (g b) = 0 := by
    rw [he, eval_map_apply, MulSemiringAction.eval_charpoly, map_zero]
  rw [MulSemiringAction.charpoly_eq, Polynomial.map_prod, eval_prod,
    Finset.prod_eq_zero_iff] at hz
  obtain ⟨σ, _, hσ⟩ := hz
  exact ⟨σ, (sub_eq_zero.mp (by simpa only [Polynomial.map_sub, map_X, map_C,
    eval_sub, eval_X, eval_C] using hσ : g b - f (σ • b) = 0)).symm⟩

variable [Field K] [Infinite K] [Algebra K B] [Algebra K F] [SMulCommClass G K B]

/-- One automorphism matches the values on the whole ring. -/
theorem exists_smul_point (f g : B →ₐ[K] F)
    (h : f.toRingHom.comp (algebraMap A B) = g.toRingHom.comp (algebraMap A B)) :
    ∃ σ : G, ∀ b, f (σ • b) = g b := by
  let P (σ : G) := ((f.comp (MulSemiringAction.toAlgHom K B σ)).equalizer g).toSubmodule
  by_contra! hn
  have hp (σ : G) : P σ ≠ ⊤ := by
    obtain ⟨b, hb⟩ := hn σ
    exact fun he => hb (show b ∈ P σ from he.symm ▸ Submodule.mem_top)
  obtain ⟨b, hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  obtain ⟨σ, hσ⟩ := exists_smul_value G f.toRingHom g.toRingHom h b
  exact hb σ hσ

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
