/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Sheaf

/-! # Comparing two rational presentations

Represent the quotient of two generic values by a regular function
near the generic point. On a smaller common open, injectivity turns
the equation of generic values into an equation of sections. The
second presentation therefore has the same quotient.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

private theorem containsGeneric {X : Scheme.{u}} [IsIntegral X] (V : X.Opens)
    [h : Nonempty V] : genericPoint X ∈ V := by
  obtain ⟨x⟩ := h
  exact (genericPoint_specializes x.val).mem_open V.isOpen x.property

private theorem nonempty_of_nonzero_section {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {x : Γ(M, U)} (hx : x ≠ 0) : Nonempty U := by
  by_contra empty
  have hU := (Opens.not_nonempty_iff_eq_bot U).mp fun h => empty h.to_subtype
  have : Subsingleton Γ(X, U) := CommRingCat.subsingleton_of_isTerminal
    (X.sheaf.isTerminalOfEqEmpty hU)
  have : Subsingleton Γ(M, U) := Module.subsingleton Γ(X, U) Γ(M, U)
  exact hx (Subsingleton.elim _ _)

theorem exists_forall_eq_mul_of_presentations
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)
    (φ φ' : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField : Type u))
    (hnat : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m)
    (hnat' : ∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
      ∀ m : Γ(M, U), φ' V (M.presheaf.map (homOfLE h).op m) = φ' U m)
    (hsmul : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
      φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m)
    (hsmul' : ∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
      φ' U (a • m) = algebraMap Γ(X, U) X.functionField a * φ' U m)
    (hinj : ∀ U : X.Opens, Nonempty U → Function.Injective (φ U))
    (hinj' : ∀ U : X.Opens, Nonempty U → Function.Injective (φ' U))
    (hsec : ∃ (U : X.Opens) (m : Γ(M, U)), m ≠ 0) :
    ∃ g : X.functionField, g ≠ 0 ∧ ∀ (U : X.Opens) [Nonempty U] (m : Γ(M, U)),
      φ' U m = g * φ U m := by
  obtain ⟨U, x, hx⟩ := hsec
  have : Nonempty U := nonempty_of_nonzero_section (M := M) hx
  have nz : φ U x ≠ 0 := fun h => hx (hinj U inferInstance (h.trans (map_zero _).symm))
  have nz' : φ' U x ≠ 0 := fun h => hx (hinj' U inferInstance (h.trans (map_zero _).symm))
  refine ⟨φ' U x / φ U x, div_ne_zero nz' nz, ?_⟩
  intro V _ y
  obtain ⟨T, ht, a, ha⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) (φ V y / φ U x)
  let W := T ⊓ (U ⊓ V)
  have hw : genericPoint X ∈ W := ⟨ht, containsGeneric U, containsGeneric V⟩
  have : Nonempty W := ⟨⟨_, hw⟩⟩
  let i : W ≤ U := inf_le_right.trans inf_le_left
  let j : W ≤ V := inf_le_right.trans inf_le_right
  let k : W ≤ T := inf_le_left
  let r := X.presheaf.map (homOfLE k).op a
  have value : algebraMap Γ(X, W) X.functionField r = φ V y / φ U x :=
    (X.presheaf.germ_res_apply (homOfLE k) (genericPoint X) hw a).trans ha
  have relation : M.presheaf.map (homOfLE j).op y =
      r • M.presheaf.map (homOfLE i).op x := by
    apply hinj W inferInstance
    rw [hsmul, hnat V W j inferInstance, hnat U W i inferInstance, value, div_mul_cancel₀ _ nz]
  calc
    φ' V y = φ' W (M.presheaf.map (homOfLE j).op y) := (hnat' V W j inferInstance y).symm
    _ = (φ V y / φ U x) * φ' U x := by
      rw [relation, hsmul', value, hnat' U W i inferInstance]
    _ = φ' U x / φ U x * φ V y := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

end AlgebraicGeometry.Scheme.Modules
