/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitNaturality
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # The cusp correspondence on geometric outer classes -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.CuspidalInertia

/-- The Galois-equivariant cusp correspondence descends to the original
quotient by geometric inner automorphisms. -/
def cuspOuterCorrespondence
    {E F Γ S T : Type*} [Group E] [Group F] [Group Γ]
    [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalGroup F]
    [MulAction Γ S] [MulAction Γ T]
    (q : E →* Γ) (r : F →* Γ)
    (C : S → Subgroup q.ker) (D : T → Subgroup r.ker)
    (hD : Function.Injective fun s => (D s).map (TopologicalAbelianization.mk r.ker))
    (h : ∀ φ : OverQuotientEquiv q r,
      let ψ := kernelContinuousMulEquiv φ.val q r φ.property
      ∃ τ : S ≃ T,
        (∀ s, ∃ a : r.ker, (C s).map ψ.toMonoidHom =
          (D (τ s)).map (MulAut.conj a).toMonoidHom) ∧
        (∀ (σ : Γ) (s : S), τ (σ • s) = σ • τ s)) :
    OuterEquiv q r → {τ : S ≃ T // ∀ (σ : Γ) (s : S), τ (σ • s) = σ • τ s} := by
  classical
  choose τ ht using h
  refine Quotient.lift (fun φ => ⟨τ φ, (ht φ).2⟩) ?_
  intro φ φ' hh
  obtain ⟨a, ha, hag⟩ := hh
  let b : r.ker := ⟨a, ha⟩
  let f := kernelContinuousMulEquiv φ.val q r φ.property
  let f' := kernelContinuousMulEquiv φ'.val q r φ'.property
  have hf : f'.toMonoidHom = (MulAut.conj b).toMonoidHom.comp f.toMonoidHom :=
    MonoidHom.ext (fun x => Subtype.ext (hag x.val))
  apply Subtype.ext
  exact cuspLabelEquiv_eq_of_target_conj f.toMonoidHom f'.toMonoidHom b hf C D hD
    (τ φ) (τ φ') (ht φ).1 (ht φ').1

end AnabelianGeometry.CuspidalInertia
