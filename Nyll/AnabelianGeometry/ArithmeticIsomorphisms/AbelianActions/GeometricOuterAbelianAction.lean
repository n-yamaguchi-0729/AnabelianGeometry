/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # The abelian action of an arithmetic geometric outer isomorphism -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

section

variable {P Q Γ : Type*} [Group P] [Group Q] [Group Γ]
  [TopologicalSpace P] [TopologicalSpace Q] [IsTopologicalGroup P] [IsTopologicalGroup Q]
  {p : P →* Γ} {q : Q →* Γ}

/-- The map on the full topological abelianizations of the two geometric kernels. -/
def OverQuotientEquiv.geometricAbelianAction (e : OverQuotientEquiv p q) :
    TopologicalAbelianization p.ker ≃ₜ* TopologicalAbelianization q.ker :=
  TopologicalAbelianization.congr (kernelContinuousMulEquiv e.val p q e.property)

/-- An inner change by a geometric element is trivial on the geometric abelianization. -/
theorem GeometricInnerRelated.geometricAbelianAction_eq
    {e f : OverQuotientEquiv p q} (h : GeometricInnerRelated e f) :
    e.geometricAbelianAction = f.geometricAbelianAction := by
  obtain ⟨a, ha, h⟩ := h
  let c : q.ker := ⟨a, ha⟩
  let E := kernelContinuousMulEquiv e.val p q e.property
  let F := kernelContinuousMulEquiv f.val p q f.property
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk p.ker z
  change TopologicalAbelianization.congr E (TopologicalAbelianization.mk p.ker x) =
    TopologicalAbelianization.congr F (TopologicalAbelianization.mk p.ker x)
  rw [TopologicalAbelianization.congr_apply_mk, TopologicalAbelianization.congr_apply_mk]
  have hx : F x = c * E x * c⁻¹ := Subtype.ext (h x.val)
  rw [hx, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- The full geometric abelian action is well defined on outer classes over the fixed base. -/
def OuterEquiv.geometricAbelianAction :
    OuterEquiv p q → (TopologicalAbelianization p.ker ≃ₜ* TopologicalAbelianization q.ker) :=
  Quotient.lift OverQuotientEquiv.geometricAbelianAction
    (fun _ _ h => GeometricInnerRelated.geometricAbelianAction_eq h)

/-- The action on a represented class is the action of its representative. -/
@[simp]
theorem OuterEquiv.geometricAbelianAction_mk (e : OverQuotientEquiv p q) :
    (OuterEquiv.mk e).geometricAbelianAction = e.geometricAbelianAction := rfl

/-- The identity outer class gives the identity on the geometric abelianization. -/
theorem OuterEquiv.geometricAbelianAction_refl :
    (OuterEquiv.refl p).geometricAbelianAction =
      ContinuousMulEquiv.refl (TopologicalAbelianization p.ker) := by
  apply ContinuousMulEquiv.ext
  intro a
  obtain ⟨z, rfl⟩ := TopologicalAbelianization.surjective_mk p.ker a
  change TopologicalAbelianization.congr
    (kernelContinuousMulEquiv (ContinuousMulEquiv.refl P) p p (fun _ => rfl))
    (TopologicalAbelianization.mk p.ker z) = TopologicalAbelianization.mk p.ker z
  rw [TopologicalAbelianization.congr_apply_mk]
  rfl

/-- Composition of marked outer classes induces composition on the geometric
abelianizations. -/
theorem OuterEquiv.geometricAbelianAction_trans
    {R : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    {r : R →* Γ} (e : OuterEquiv p q) (f : OuterEquiv q r) :
    (e.trans f).geometricAbelianAction =
      e.geometricAbelianAction.trans f.geometricAbelianAction := by
  refine Quotient.inductionOn₂ e f ?_
  intro e f
  apply ContinuousMulEquiv.ext
  intro a
  obtain ⟨z, rfl⟩ := TopologicalAbelianization.surjective_mk p.ker a
  change (e.trans f).geometricAbelianAction (TopologicalAbelianization.mk p.ker z) =
    f.geometricAbelianAction (e.geometricAbelianAction (TopologicalAbelianization.mk p.ker z))
  simp only [OverQuotientEquiv.geometricAbelianAction, TopologicalAbelianization.congr_apply_mk]
  rfl

end

end AnabelianGeometry.ArithmeticIsomorphisms
