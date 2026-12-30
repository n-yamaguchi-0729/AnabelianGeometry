/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.ArithmeticPrimaryGeometricKernel

/-! # Comparing arithmetic primary quotients via a common marked source -/

@[expose] public section

noncomputable section

open ProCGroups

namespace ProCGroups.Abelian

universe u v

private theorem primaryMk_kernel_iff {V : Type u} [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] (D : Subgroup V) [D.Normal] [CompactSpace D]
    (p : ℕ) [Fact p.Prime] (d : D) :
    arithmeticPrimaryMk p D d.val = 1 ↔ AbelianProPQuotient.mk p D d = 1 := by
  change ((d.val : V) : ArithmeticPrimaryQuotient p D) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff (N := arithmeticPrimaryKernel p D) d.val]
  constructor
  · rintro ⟨x, hx, hxd⟩
    exact (AbelianProPQuotient.mem_kernel p D).mp ((Subtype.ext hxd : x = d) ▸ hx)
  · intro hd
    exact ⟨d, (AbelianProPQuotient.mem_kernel p D).mpr hd, rfl⟩

/-- A geometric primary comparison that commutes on representatives of the
common étale source retains the same arithmetic primary quotient. -/
theorem exists_arithmeticPrimaryEquiv_of_commonSource
    {P U V : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    (p : ℕ) [Fact p.Prime] (π : P →ₜ* Γ) (ρ : U →ₜ* Γ) (σ : V →ₜ* Γ)
    [CompactSpace ρ.toMonoidHom.ker] [CompactSpace σ.toMonoidHom.ker]
    (f : P →ₜ* U) (g : P →ₜ* V) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hρ : ∀ x, ρ (f x) = π x) (hσ : ∀ x, σ (g x) = π x)
    (E : AbelianProPQuotient p ρ.toMonoidHom.ker ≃ₜ*
      AbelianProPQuotient p σ.toMonoidHom.ker)
    (hE : ∀ x : π.toMonoidHom.ker,
      E (AbelianProPQuotient.mk p _ (arithmeticPrimaryGeometricMap π ρ f hρ x)) =
        AbelianProPQuotient.mk p _ (arithmeticPrimaryGeometricMap π σ g hσ x)) :
    ∃ A : ArithmeticPrimaryQuotient p ρ.toMonoidHom.ker ≃ₜ*
      ArithmeticPrimaryQuotient p σ.toMonoidHom.ker,
      (∀ x, A (arithmeticPrimaryMk p ρ.toMonoidHom.ker (f x)) =
        arithmeticPrimaryMk p σ.toMonoidHom.ker (g x)) ∧
      ∀ a, arithmeticPrimaryProjection p σ (A a) = arithmeticPrimaryProjection p ρ a := by
  let D := ρ.toMonoidHom.ker
  let D' := σ.toMonoidHom.ker
  let q := (arithmeticPrimaryMk p D).comp f
  let q' := (arithmeticPrimaryMk p D').comp g
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p D)).comp hf
  have hq' : Function.Surjective q' :=
    (QuotientGroup.mk'_surjective (arithmeticPrimaryKernel p D')).comp hg
  have hπ (x : P) : q x = 1 → π x = 1 := by
    intro hx
    exact (hρ x).symm.trans ((congrArg (arithmeticPrimaryProjection p ρ) hx).trans (map_one _))
  have hπ' (x : P) : q' x = 1 → π x = 1 := by
    intro hx
    exact (hσ x).symm.trans ((congrArg (arithmeticPrimaryProjection p σ) hx).trans (map_one _))
  have hrep (x : P) (hx : π x = 1) : q x = 1 ↔ q' x = 1 := by
    let z : π.toMonoidHom.ker := ⟨x, hx⟩
    let zρ := arithmeticPrimaryGeometricMap π ρ f hρ z
    let zσ := arithmeticPrimaryGeometricMap π σ g hσ z
    have hz : E (AbelianProPQuotient.mk p D zρ) = AbelianProPQuotient.mk p D' zσ := hE z
    have h₁ : q x = 1 ↔ AbelianProPQuotient.mk p D zρ = 1 := primaryMk_kernel_iff D p zρ
    have h₂ : q' x = 1 ↔ AbelianProPQuotient.mk p D' zσ = 1 := primaryMk_kernel_iff D' p zσ
    rw [h₁, h₂, ← hz, ← map_one E, E.injective.eq_iff]
  have hker : q.toMonoidHom.ker = q'.toMonoidHom.ker :=
    Subgroup.ext fun x => ⟨fun hx => (hrep x (hπ x hx)).mp hx,
      fun hx => (hrep x (hπ' x hx)).mpr hx⟩
  have : IsClosed (arithmeticPrimaryKernel p D : Set U) :=
    (AbelianProPQuotient.kernel_isClosed p D).isCompact.image continuous_subtypeVal |>.isClosed
  have : IsClosed (arithmeticPrimaryKernel p D' : Set V) :=
    (AbelianProPQuotient.kernel_isClosed p D').isCompact.image continuous_subtypeVal |>.isClosed
  let e := continuousQuotientByKernelEquiv q hq
  let e' := continuousQuotientByKernelEquiv q' hq'
  let I := QuotientGroup.congrₜ q.toMonoidHom.ker q'.toMonoidHom.ker
    (ContinuousMulEquiv.refl P) ((Subgroup.map_id _).trans hker)
  let A := e.symm.trans (I.trans e')
  have he (x : P) : e (QuotientGroup.mk' q.toMonoidHom.ker x) = q x := rfl
  have hA (x : P) : A (q x) = q' x := by
    change e' (I (e.symm (q x))) = q' x
    rw [← he x, e.symm_apply_apply]
    rfl
  refine ⟨A, hA, ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := hq a
  rw [hA]
  exact (hσ x).trans (hρ x).symm

end ProCGroups.Abelian
