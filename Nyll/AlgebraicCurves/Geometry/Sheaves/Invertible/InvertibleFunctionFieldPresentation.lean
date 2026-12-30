/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import StacksFrontier.AlgebraicGeometry.SheafDescent.Basic

/-! # Generic coordinates for invertible modules -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] {M : X.Modules}

theorem genericOverlap (U V : X.Opens) [a : Nonempty U] [b : Nonempty V] :
    Nonempty (U ⊓ V : X.Opens) := by
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
    ⟨p.val, p.property⟩ ⟨q.val, q.property⟩
  exact ⟨⟨z, hz⟩⟩

private theorem genericRestriction {U V : X.Opens} [Nonempty U] [ne : Nonempty V]
    (i : V ≤ U) (a : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE i).op a) = X.germToFunctionField U a := by
  obtain ⟨v⟩ := ne
  exact X.presheaf.germ_res_apply (homOfLE i) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨v.val, trivial, v.property⟩) a

omit [IsIntegral X] in
private theorem twoSteps {U V W : X.Opens} (i : W ≤ V) (j : V ≤ U) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE i).op (M.presheaf.map (homOfLE j).op s) =
      M.presheaf.map (homOfLE (i.trans j)).op s :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE j).op (homOfLE i).op s).symm

theorem IsInvertible.restriction_injective (line : IsInvertible M)
    {U V : X.Opens} [Nonempty V] (i : V ≤ U) :
    Function.Injective (M.presheaf.map (homOfLE i).op) := by
  intro a b same
  choose W s mem frame using fun z : U => line.exists_isFrameOn z.val
  let A (z : U) := U ⊓ W z
  have cover : U ≤ ⨆ z : U, A z := fun z hz =>
    Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hz, mem ⟨z, hz⟩⟩
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  refine TopCat.Sheaf.eq_of_locally_eq' F A U (fun z => homOfLE inf_le_left) cover a b fun z => ?_
  have : Nonempty (A z) := ⟨⟨z.val, z.property, mem z⟩⟩
  have := genericOverlap V (A z)
  let e := (frame z).toTrivialization (W := W z) le_rfl le_rfl
  let p := homOfLE (inf_le_right : A z ≤ W z)
  let q := homOfLE (inf_le_right : V ⊓ A z ≤ A z)
  apply (e.θ _ p).injective
  apply X.germToFunctionField_injective (A z)
  erw [← genericRestriction q.le, ← genericRestriction q.le, ← e.θ_naturality p q,
    ← e.θ_naturality p q]
  have equality := congrArg (M.presheaf.map (homOfLE (inf_le_left : V ⊓ A z ≤ V)).op) same
  rw [twoSteps, twoSteps] at equality
  unfold q
  erw [twoSteps, twoSteps, equality]

variable {W : X.Opens} (e : Stacks.SheafDescent.Trivialization X.presheaf M.val W)

private def readOn (U : X.Opens) : Γ(M, U) →+ (X.functionField : Type u) := by
  classical
  let A := U ⊓ W
  exact if h : Nonempty A then
    (X.germToFunctionField A).hom.toAddMonoidHom.comp
      ((e.θ A (homOfLE inf_le_right)).toAddEquiv.toAddMonoidHom.comp
        (M.presheaf.map (homOfLE inf_le_left).op).hom)
  else 0

private theorem readOn_eq [Nonempty W] (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
    let _ := genericOverlap U W
    readOn e U s = X.germToFunctionField (U ⊓ W)
      (e.θ _ (homOfLE inf_le_right) (M.presheaf.map (homOfLE inf_le_left).op s)) := by
  have h := genericOverlap U W
  simp only [readOn, dite_eq_left h]
  rfl

theorem IsInvertible.exists_functionField_presentation
    {X : Scheme.{u}} [IsIntegral X] (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ φ : ∀ U : X.Opens, Γ(M, U) →+ (X.functionField : Type u),
      (∀ (U V : X.Opens) (h : V ≤ U), Nonempty V →
          ∀ m : Γ(M, U), φ V (M.presheaf.map (homOfLE h).op m) = φ U m) ∧
      (∀ (U : X.Opens) [Nonempty U] (a : Γ(X, U)) (m : Γ(M, U)),
          φ U (a • m) = algebraMap Γ(X, U) X.functionField a * φ U m) ∧
      (∀ U : X.Opens, Nonempty U → Function.Injective (φ U)) :=
  by
    obtain ⟨W, t, point, frame⟩ := hM.exists_isFrameOn (genericPoint X)
    have : Nonempty W := ⟨⟨_, point⟩⟩
    let e := frame.toTrivialization (W := W) le_rfl le_rfl
    refine ⟨readOn e, ?_, ?_, ?_⟩
    · intro U V i ne s
      have : Nonempty U := ne.map (Set.inclusion i)
      have := genericOverlap U W
      have := genericOverlap V W
      let k : V ⊓ W ≤ U ⊓ W := inf_le_inf_right W i
      erw [readOn_eq, readOn_eq, ← genericRestriction k, ← e.θ_naturality, twoSteps, twoSteps]
      rfl
    · intro U ne a s
      have := genericOverlap U W
      erw [readOn_eq, readOn_eq, M.map_smul,
        (e.θ (U ⊓ W) (homOfLE inf_le_right)).map_smul, smul_eq_mul, map_mul,
        genericRestriction (inf_le_left : U ⊓ W ≤ U)]
      rfl
    · intro U ne a b eq
      have := genericOverlap U W
      rw [readOn_eq, readOn_eq] at eq
      exact hM.restriction_injective (inf_le_left : U ⊓ W ≤ U)
        ((e.θ _ (homOfLE inf_le_right)).injective (X.germToFunctionField_injective _ eq))

end

end AlgebraicGeometry.Scheme.Modules
