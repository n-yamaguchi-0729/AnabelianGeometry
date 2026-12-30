/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Inertia invariance from the prime-to-characteristic comparison -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u v w

/-- An injective geometric primary comparison through the arithmetic group
forces the coefficient Galois action to be trivial. -/
theorem geometricPrimaryGaloisAut_eq_self_of_injective_arithmeticComparison
    (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k L) f : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k L) f)
    (p : ℕ) [Fact p.Prime] {H : Type (u + 1)} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H]
    (r : π₁ᵉᵗ(x ≫ pullback.snd (Spec.algebraMap k L) f) →ₜ* H)
    (hr : Function.Injective (AbelianProPQuotient.map p
      (r.comp (fundamentalGroupHom (pullback.snd (Spec.algebraMap k L) f) x))))
    (σ : Gal(L/k)) (a : AbelianProPQuotient p (π₁ᵉᵗ(x))) :
    geometricPrimaryGaloisAut k L f x p σ a = a := by
  let ι := fundamentalGroupHom (pullback.snd (Spec.algebraMap k L) f) x
  let π := arithmeticFundamentalGroupHom k L f (x ≫ pullback.snd (Spec.algebraMap k L) f)
  let T := geometricFundamentalGroupKernelEquiv k L X f x
  obtain ⟨c, hc⟩ := (arithmetic_exactSequence_of_isSepClosure k L X f x).2.1 σ
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(x)) a
  let g := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker c (T d)
  let b := T.symm g
  have hb : ι b = c * ι d * c⁻¹ := congrArg Subtype.val (T.apply_symm_apply g)
  have hσ := geometricPrimaryGaloisAut_mk_of_conjugate k L f x p c d b hb
  rw [hc] at hσ
  rw [hσ]
  apply hr
  let q := (AbelianProPQuotient.mk p H).comp r
  have hbc : q (ι b) = q (ι d) := by
    rw [hb, map_mul, map_mul, map_inv, mul_comm (q c) (q (ι d)), mul_assoc,
      mul_inv_cancel, mul_one]
  exact hbc

/-- A bijective invariant specialization identifies its target with the
actual torsion-free inertia coinvariants. -/
theorem inertiaTorsionFreeDescent_bijective_of_bijective_specialization
    (p : ℕ) [Fact p.Prime] {I : Type w} [Monoid I]
    {A : Type v} {B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ_[p] A] [Module ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] B]
    (ρ : Representation ℤ_[p] I A) (s : A →ₗ[ℤ_[p]] B)
    (hs : ∀ i, s.comp (ρ i) = s) (h : Function.Bijective s) :
    Function.Bijective (inertiaTorsionFreeDescent p ρ s hs) := by
  let τ := inertiaTorsionFreeProjection p ρ
  refine ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨x, rfl⟩ := inertiaTorsionFreeProjection_surjective p ρ a
    obtain ⟨y, rfl⟩ := inertiaTorsionFreeProjection_surjective p ρ b
    have he : s x = s y :=
      (inertiaTorsionFreeDescent_projection p ρ s hs x).symm.trans
        (hab.trans (inertiaTorsionFreeDescent_projection p ρ s hs y))
    exact congrArg τ (h.injective he)
  · intro b
    obtain ⟨a, rfl⟩ := h.surjective b
    exact ⟨τ a, inertiaTorsionFreeDescent_projection p ρ s hs a⟩

end AnabelianGeometry.WeightFiltration
