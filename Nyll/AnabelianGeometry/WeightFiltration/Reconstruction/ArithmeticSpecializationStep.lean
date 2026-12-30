/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ArithmeticSpecializationSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFromFrobeniusActions

/-! # Specializing an arithmetic comparison over a decomposition group -/

@[expose] public section

open ProCGroups AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

variable {G H Gₛ Hₛ Γ Γₛ D : Type*}
  [Group G] [Group H] [Group Gₛ] [Group Hₛ] [Group Γ] [Group Γₛ] [Group D]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Gₛ] [TopologicalSpace Hₛ]
  [TopologicalSpace Γₛ]

/-- The actions of corresponding generic and residue labels agree on the
image of geometric specialization, after choosing representatives. -/
def IntertwinesSpecializationLifts
    (p : G →* Γ) (pₛ : Gₛ →* Γₛ) (s : p.ker →ₜ* pₛ.ker)
    (genericLabel : D →* Γ) (residueLabel : D →* Γₛ) : Prop :=
  ∀ δ : D, ∃ (a : G) (b : Gₛ), p a = genericLabel δ ∧ pₛ b = residueLabel δ ∧
    ∀ x : p.ker, s (MulAut.conjNormal a x) = MulAut.conjNormal b (s x)

/-- Compatible decomposition action and a commuting geometric square determine the
specialized arithmetic comparison over the residue labels. -/
theorem existsUnique_arithmeticSpecialization_of_geometricSquare
    [IsTopologicalGroup Gₛ] [IsTopologicalGroup Hₛ]
    [CompactSpace Gₛ] [CompactSpace Hₛ] [T2Space Hₛ] [T2Space Γₛ]
    {p : G →* Γ} {q : H →* Γ} (pₛ : Gₛ →ₜ* Γₛ) (qₛ : Hₛ →ₜ* Γₛ)
    (hpₛ : Function.Surjective pₛ) (hGₛ : Subgroup.center pₛ.ker = ⊥)
    (hHₛ : Subgroup.center qₛ.ker = ⊥)
    (s : p.ker →ₜ* pₛ.ker) (t : q.ker →ₜ* qₛ.ker) (hs : Function.Surjective s)
    (e : OverQuotientEquiv p q) (v : pₛ.ker ≃ₜ* qₛ.ker)
    (hv : ∀ x : p.ker, v (s x) = t (kernelContinuousMulEquiv e.val p q e.property x))
    (genericLabel : D →* Γ) (residueLabel : D →* Γₛ) (hres : Function.Surjective residueLabel)
    (hp : IntertwinesSpecializationLifts p pₛ.toMonoidHom s genericLabel residueLabel)
    (hq : IntertwinesSpecializationLifts q qₛ.toMonoidHom t genericLabel residueLabel) :
    ∃! E : OverQuotientEquiv pₛ.toMonoidHom qₛ.toMonoidHom, IsArithmeticSpecialization s t e E := by
  let E := kernelContinuousMulEquiv e.val p q e.property
  apply existsUnique_arithmeticSpecialization_of_decomposition p q pₛ qₛ hpₛ hGₛ hHₛ
    e.val.toMulEquiv e.property (MulEquiv.refl p.ker) (MulEquiv.refl q.ker) E.toMulEquiv
    (fun _ => rfl) s.toMonoidHom t.toMonoidHom hs v hv
  intro σ
  obtain ⟨δ, hδ⟩ := hres σ
  obtain ⟨a, aₛ, ha, haₛ, haAction⟩ := hp δ
  obtain ⟨b, bₛ, hb, hbₛ, hbAction⟩ := hq δ
  exact ⟨a, b, aₛ, bₛ, MulAut.conjNormal a, MulAut.conjNormal b, ha.trans hb.symm,
    haₛ.trans hδ, hbₛ.trans hδ, fun _ => rfl, fun _ => rfl, haAction, hbAction⟩

end AnabelianGeometry.WeightFiltration
