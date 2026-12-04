/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.MarkedArithmeticPreimage
public import Nyll.ProCGroups.Abelian.ArithmeticMetabelianMixedQuotient

/-!
# Geometric metabelianization of the same marked arithmetic comparison

The given continuous equivalence over the retained base preserves the actual second derived
geometric kernel. Quotienting therefore keeps the original map on representatives and its
original arithmetic labels.
-/

@[expose] public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma

open FiniteStepSolvableQuotients

universe u v w

variable {P : Type u} {Q : Type v} {Γ : Type w}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [Group Γ] [TopologicalSpace Γ]

/-- The original marked equivalence carries the actual second geometric
derived subgroup onto its counterpart. -/
theorem arithmeticSecondDerived_map_eq
    (e : P ≃ₜ* Q) (qP : P →ₜ* Γ) (qQ : Q →ₜ* Γ)
    (he : ∀ x, qQ (e x) = qP x) :
    (arithmeticSecondDerived qP.toMonoidHom.ker).map e.toMulEquiv.toMonoidHom =
      arithmeticSecondDerived qQ.toMonoidHom.ker := by
  let d := kernelContinuousMulEquiv e qP.toMonoidHom qQ.toMonoidHom he
  let f := ContinuousMonoidHom.toContinuousMonoidHom d
  let g := ContinuousMonoidHom.toContinuousMonoidHom d.symm
  apply le_antisymm
  · rintro y ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨d z, topDerived_map_le f 2 ⟨z, hz, rfl⟩, rfl⟩
  · rintro y ⟨z, hz, rfl⟩
    refine ⟨(d.symm z).val,
      ⟨d.symm z, topDerived_map_le g 2 ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
    exact congrArg Subtype.val (d.apply_symm_apply z)

/-- Metabelianize the original arithmetic equivalence over the same base. -/
noncomputable def arithmeticMetabelianCongr
    (e : P ≃ₜ* Q) (qP : P →ₜ* Γ) (qQ : Q →ₜ* Γ)
    (he : ∀ x, qQ (e x) = qP x) :
    ArithmeticMetabelianQuotient qP.toMonoidHom.ker ≃ₜ*
      ArithmeticMetabelianQuotient qQ.toMonoidHom.ker :=
  QuotientGroup.congrₜ (arithmeticSecondDerived qP.toMonoidHom.ker)
    (arithmeticSecondDerived qQ.toMonoidHom.ker) e
    (arithmeticSecondDerived_map_eq e qP qQ he)

/-- Metabelianization retains the specified map on original representatives. -/
theorem arithmeticMetabelianCongr_apply_mk
    (e : P ≃ₜ* Q) (qP : P →ₜ* Γ) (qQ : Q →ₜ* Γ)
    (he : ∀ x, qQ (e x) = qP x) (x : P) :
    arithmeticMetabelianCongr e qP qQ he
      (arithmeticMetabelianMk qP.toMonoidHom.ker x) =
        arithmeticMetabelianMk qQ.toMonoidHom.ker (e x) := rfl

/-- The descended map still lies over the original arithmetic base. -/
theorem arithmeticMetabelianCongr_over_base
    (e : P ≃ₜ* Q) (qP : P →ₜ* Γ) (qQ : Q →ₜ* Γ)
    (he : ∀ x, qQ (e x) = qP x) (x : ArithmeticMetabelianQuotient qP.toMonoidHom.ker) :
    arithmeticMetabelianProjection qQ (arithmeticMetabelianCongr e qP qQ he x) =
      arithmeticMetabelianProjection qP x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticSecondDerived qP.toMonoidHom.ker) x
  exact he y

/-- An injective change of the retained base changes no geometric kernel
and hence no arithmetic metabelian quotient. -/
noncomputable def arithmeticMetabelianBaseEmbeddingEquiv
    {Λ : Type*} [Group Λ] [TopologicalSpace Λ]
    (q : P →ₜ* Γ) (i : Γ →ₜ* Λ) (hi : Function.Injective i) :
    ArithmeticMetabelianQuotient q.toMonoidHom.ker ≃ₜ*
      ArithmeticMetabelianQuotient (i.comp q).toMonoidHom.ker := by
  have hker : (i.comp q).toMonoidHom.ker = q.toMonoidHom.ker :=
    MonoidHom.ker_comp_of_injective q.toMonoidHom i.toMonoidHom hi
  refine QuotientGroup.congrₜ (arithmeticSecondDerived q.toMonoidHom.ker)
    (arithmeticSecondDerived (i.comp q).toMonoidHom.ker) (ContinuousMulEquiv.refl P) ?_
  change (arithmeticSecondDerived q.toMonoidHom.ker).map (MonoidHom.id P) = _
  rw [Subgroup.map_id, hker]

/-- The base-embedding comparison keeps every original representative. -/
theorem arithmeticMetabelianBaseEmbeddingEquiv_apply_mk
    {Λ : Type*} [Group Λ] [TopologicalSpace Λ]
    (q : P →ₜ* Γ) (i : Γ →ₜ* Λ) (hi : Function.Injective i) (x : P) :
    arithmeticMetabelianBaseEmbeddingEquiv q i hi
      (arithmeticMetabelianMk q.toMonoidHom.ker x) =
        arithmeticMetabelianMk (i.comp q).toMonoidHom.ker x := rfl

/-- The base-embedding comparison keeps the same label through that embedding. -/
theorem arithmeticMetabelianBaseEmbeddingEquiv_over_base
    {Λ : Type*} [Group Λ] [TopologicalSpace Λ]
    (q : P →ₜ* Γ) (i : Γ →ₜ* Λ) (hi : Function.Injective i)
    (x : ArithmeticMetabelianQuotient q.toMonoidHom.ker) :
    arithmeticMetabelianProjection (i.comp q)
      (arithmeticMetabelianBaseEmbeddingEquiv q i hi x) =
        i (arithmeticMetabelianProjection q x) := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticSecondDerived q.toMonoidHom.ker) x
  rfl

end ProCGroups.Abelian.MixedAbelianProSigma
