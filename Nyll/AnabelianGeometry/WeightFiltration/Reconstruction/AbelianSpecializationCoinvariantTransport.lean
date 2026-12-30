/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.InertiaActionReindex
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.InertiaQuotientFunctoriality

/-! # Transport of torsion-free inertia coinvariants along specialization -/

public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

universe u v w x i j

/-- A completed specialization gives the same torsion-free inertia
coinvariants on the original fibres when their comparison maps intertwine
specialization and the completed inertia labels induce all original labels. -/
theorem inertiaTorsionFreeDescent_bijective_of_fiberComparison
    (p : ℕ) [Fact p.Prime] {I : Type i} {J : Type j} [Monoid I] [Monoid J]
    {A : Type u} {B : Type v} {C : Type w} {D : Type x}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module ℤ_[p] A] [Module ℤ_[p] B] [Module ℤ_[p] C] [Module ℤ_[p] D]
    [Module.IsTorsionFree ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] D]
    (ρ : Representation ℤ_[p] I A) (τ : Representation ℤ_[p] J C)
    (r : J →* I) (hr : Function.Surjective r)
    (e : A ≃ₗ[ℤ_[p]] C) (k : B ≃ₗ[ℤ_[p]] D)
    (hCoeff : ∀ j a, e (ρ (r j) a) = τ j (e a))
    (s : A →ₗ[ℤ_[p]] B) (t : C →ₗ[ℤ_[p]] D)
    (hSpec : ∀ a, k (s a) = t (e a))
    (hInv : ∀ j, t.comp (τ j) = t)
    (hBij : Function.Bijective (inertiaTorsionFreeDescent p τ t hInv)) :
    ∃ hInv' : ∀ i, s.comp (ρ i) = s,
      Function.Bijective (inertiaTorsionFreeDescent p ρ s hInv') := by
  let ρ' := ρ.comp r
  have hInv' (j : J) : s.comp (ρ' j) = s := by
    apply LinearMap.ext
    intro a
    apply k.injective
    change k (s (ρ (r j) a)) = k (s a)
    rw [hSpec, hCoeff, hSpec]
    exact LinearMap.congr_fun (hInv j) (e a)
  let S := inertiaTorsionFreeDescent p ρ' s hInv'
  let T := inertiaTorsionFreeDescent p τ t hInv
  have hT (a : A) : T (inertiaTorsionFreeProjection p τ (e a)) = k (s a) :=
    (inertiaTorsionFreeDescent_projection p τ t hInv (e a)).trans (hSpec a).symm
  have hBij' : Function.Bijective S := by
    refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
    · intro z hz
      obtain ⟨a, rfl⟩ := inertiaTorsionFreeProjection_surjective p ρ' z
      have ha : s a = 0 :=
        (inertiaTorsionFreeDescent_projection p ρ' s hInv' a).symm.trans hz
      apply (inertiaTorsionFreeProjection_eq_zero_of_equivariantEquiv p ρ' τ e hCoeff a).mp
      apply hBij.injective
      rw [hT, ha, map_zero, map_zero]
    · intro b
      obtain ⟨v, hv⟩ := hBij.surjective (k b)
      obtain ⟨w, rfl⟩ := inertiaTorsionFreeProjection_surjective p τ v
      obtain ⟨a, rfl⟩ := e.surjective w
      refine ⟨inertiaTorsionFreeProjection p ρ' a, ?_⟩
      exact (inertiaTorsionFreeDescent_projection p ρ' s hInv' a).trans
        (k.injective ((hT a).symm.trans hv))
  exact inertiaTorsionFreeDescent_bijective_of_surjective_reindex p ρ r hr s hInv' hBij'

end AnabelianGeometry.WeightFiltration
