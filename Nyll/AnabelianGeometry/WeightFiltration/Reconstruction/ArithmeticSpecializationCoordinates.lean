/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ArithmeticSpecializationStep

/-! # The geometric specialization square on the arithmetic kernels -/

@[expose] public section

open ProCGroups AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable {G H Gₛ Hₛ P Q Pₛ Qₛ Γ Γₛ : Type*}
  [Group G] [Group H] [Group Gₛ] [Group Hₛ] [Group P] [Group Q] [Group Pₛ] [Group Qₛ]
  [Group Γ] [Group Γₛ]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Gₛ] [TopologicalSpace Hₛ]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Pₛ] [TopologicalSpace Qₛ]

/-- The commuting square on the native geometric mixed quotients gives the
square on the kernels of the marked arithmetic projections. Its specialization
maps have the same coordinates as `IntertwinesSpecializationLifts`. -/
theorem geometricSpecializationSquare_of_kernelCoordinates
    {p : P →* Γ} {q : Q →* Γ} {pₛ : Pₛ →* Γₛ} {qₛ : Qₛ →* Γₛ}
    (i : G ≃ₜ* p.ker) (j : H ≃ₜ* q.ker) (iₛ : Gₛ ≃ₜ* pₛ.ker) (jₛ : Hₛ ≃ₜ* qₛ.ker)
    (s : G →ₜ* Gₛ) (t : H →ₜ* Hₛ)
    (e : OverQuotientEquiv p q) (E : G ≃ₜ* H) (V : Gₛ ≃ₜ* Hₛ)
    (hE : ∀ x, (j (E x) : Q) = e.val (i x : P))
    (hV : ∀ x, V (s x) = t (E x)) :
    let S := (ContinuousMonoidHom.toContinuousMonoidHom iₛ).comp
      (s.comp (ContinuousMonoidHom.toContinuousMonoidHom i.symm))
    let T := (ContinuousMonoidHom.toContinuousMonoidHom jₛ).comp
      (t.comp (ContinuousMonoidHom.toContinuousMonoidHom j.symm))
    let Vₛ := (iₛ.symm.trans V).trans jₛ
    ∀ x : p.ker, Vₛ (S x) = T (kernelContinuousMulEquiv e.val p q e.property x) := by
  intro S T Vₛ x
  obtain ⟨y, rfl⟩ := i.surjective x
  have h : kernelContinuousMulEquiv e.val p q e.property (i y) = j (E y) :=
    Subtype.ext (hE y).symm
  rw [h]
  change jₛ (V (iₛ.symm (iₛ (s (i.symm (i y)))))) = jₛ (t (j.symm (j (E y))))
  rw [i.symm_apply_apply, iₛ.symm_apply_apply, j.symm_apply_apply, hV]

end AnabelianGeometry.WeightFiltration
