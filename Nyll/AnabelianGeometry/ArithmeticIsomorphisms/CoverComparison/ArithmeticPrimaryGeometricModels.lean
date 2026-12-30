/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.ArithmeticPrimaryCommonSource
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary

/-! # Arithmetic primary quotients from matching geometric models -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.Abelian

universe u v w

/-- Two geometric primary models over one common quotient induce the same
marked arithmetic primary quotient when their selected representatives agree. -/
theorem exists_arithmeticPrimaryEquiv_of_matchedGeometricModels
    {P U V G H Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H]
    {Γ : Type v} {D : Type w} [Group Γ] [TopologicalSpace Γ] [Group Q] [TopologicalSpace Q]
    (p : ℕ) [Fact p.Prime] (π : P →ₜ* Γ) (ρ : U →ₜ* Γ) (σ : V →ₜ* Γ)
    [CompactSpace ρ.toMonoidHom.ker] [CompactSpace σ.toMonoidHom.ker]
    (f : P →ₜ* U) (g : P →ₜ* V) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hρ : ∀ x, ρ (f x) = π x) (hσ : ∀ x, σ (g x) = π x)
    (E : D → π.toMonoidHom.ker) (hE : Function.Surjective E)
    (EG : G ≃ₜ* ρ.toMonoidHom.ker) (EH : H ≃ₜ* σ.toMonoidHom.ker)
    (u : D → G) (v : D → H) (A : AbelianProPQuotient p G ≃ₜ* Q)
    (B : AbelianProPQuotient p H ≃ₜ* Q)
    (hu : ∀ x, arithmeticPrimaryGeometricMap π ρ f hρ (E x) = EG (u x))
    (hv : ∀ x, arithmeticPrimaryGeometricMap π σ g hσ (E x) = EH (v x))
    (hAB : ∀ x, A (AbelianProPQuotient.mk p G (u x)) = B (AbelianProPQuotient.mk p H (v x))) :
    ∃ C : ArithmeticPrimaryQuotient p ρ.toMonoidHom.ker ≃ₜ*
      ArithmeticPrimaryQuotient p σ.toMonoidHom.ker,
      (∀ x, C (arithmeticPrimaryMk p ρ.toMonoidHom.ker (f x)) =
        arithmeticPrimaryMk p σ.toMonoidHom.ker (g x)) ∧
      ∀ a, arithmeticPrimaryProjection p σ (C a) = arithmeticPrimaryProjection p ρ a := by
  let R := TwoPrimeSet.primaryCongr p EG
  let S := TwoPrimeSet.primaryCongr p EH
  let C := R.symm.trans (A.trans (B.symm.trans S))
  let compare (z : π.toMonoidHom.ker) : Prop :=
    C (AbelianProPQuotient.mk p _ (arithmeticPrimaryGeometricMap π ρ f hρ z)) =
      AbelianProPQuotient.mk p _ (arithmeticPrimaryGeometricMap π σ g hσ z)
  have hc (x : D) : compare (E x) := by
    have hR : R.symm (AbelianProPQuotient.mk p _ (EG (u x))) =
        AbelianProPQuotient.mk p G (u x) :=
      (R.symm_apply_eq).mpr (TwoPrimeSet.primaryCongr_apply_mk p EG (u x)).symm
    have hB : B.symm (A (AbelianProPQuotient.mk p G (u x))) =
        AbelianProPQuotient.mk p H (v x) := (B.symm_apply_eq).mpr (hAB x)
    change C (AbelianProPQuotient.mk p _ (arithmeticPrimaryGeometricMap π ρ f hρ (E x))) =
      AbelianProPQuotient.mk p _ (arithmeticPrimaryGeometricMap π σ g hσ (E x))
    calc
      _ = S (B.symm (A (R.symm (AbelianProPQuotient.mk p _ (EG (u x)))))) :=
        congrArg (fun z => C (AbelianProPQuotient.mk p _ z)) (hu x)
      _ = S (B.symm (A (AbelianProPQuotient.mk p G (u x)))) :=
        congrArg (fun z => S (B.symm (A z))) hR
      _ = S (AbelianProPQuotient.mk p H (v x)) := congrArg S hB
      _ = _ := (TwoPrimeSet.primaryCongr_apply_mk p EH (v x)).trans
        (congrArg (AbelianProPQuotient.mk p _) (hv x).symm)
  exact exists_arithmeticPrimaryEquiv_of_commonSource p π ρ σ f g hf hg hρ hσ C
    ((hE.forall (p := compare)).mpr hc)

end ProCGroups.Abelian
