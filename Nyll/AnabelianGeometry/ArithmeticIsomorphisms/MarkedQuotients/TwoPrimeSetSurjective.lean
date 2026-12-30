/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.OuterUnivMixedComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGeometricCharacters
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.FiniteGroups.TwoPrimeSetFormation
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualMonotonicity
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Passing a marked two-prime-set quotient through a surjection -/

public section

noncomputable section

namespace ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet

open ProC FiniteGroupClass EtaleFundamentalGroups.Tame

universe u v

variable (sigma sigma' : Set ℕ)
  {P Q : Type u} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
  [IsTopologicalGroup P] [IsTopologicalGroup Q] [T2Space P] [T2Space Q]
  [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  [CompactSpace ρ.toMonoidHom.ker]

/-- A marked surjection killing only elements of the geometric formation kernel
induces an equivalence on the arithmetic quotients. It agrees with the given
surjection on representatives and retains the marking. -/
theorem exists_arithmeticEquiv_of_surjective
    (q : P →ₜ* Q) (hq : Function.Surjective q) (hbase : ∀ g, ρ (q g) = π g)
    (hk : q.toMonoidHom.ker ≤ arithmeticKernel sigma sigma' π.toMonoidHom.ker)
    [CompactSpace P] :
    ∃ e : ArithmeticQuotient sigma sigma' π.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma sigma' ρ.toMonoidHom.ker,
      (∀ g, e (arithmeticMk sigma sigma' π.toMonoidHom.ker g) =
        arithmeticMk sigma sigma' ρ.toMonoidHom.ker (q g)) ∧
      ∀ z, arithmeticProjection sigma sigma' ρ (e z) = arithmeticProjection sigma sigma' π z := by
  let D := π.toMonoidHom.ker
  let E := ρ.toMonoidHom.ker
  have hmem (x : D) : q x.val ∈ E := (hbase x.val).trans x.property
  let f : D →ₜ* E :=
    { toMonoidHom := (q.toMonoidHom.comp D.subtype).codRestrict E hmem
      continuous_toFun := (q.continuous.comp continuous_subtypeVal).subtype_mk hmem }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hq y.val
    have hxD : x ∈ D := (hbase x).symm.trans ((congrArg ρ hx).trans y.property)
    exact ⟨⟨x, hxD⟩, Subtype.ext hx⟩
  let m : D →ₜ* Quotient (G := D) sigma sigma' := mk sigma sigma'
  have hkm : f.toMonoidHom.ker ≤ m.toMonoidHom.ker := by
    intro x hx
    have hq₀ : q x.val = 1 := congrArg (fun y : E => y.val) (show f x = 1 from hx)
    obtain ⟨a, ha, he⟩ := hk hq₀
    have hax : a = x := Subtype.ext he
    exact (QuotientGroup.eq_one_iff (N := kernel sigma sigma' D) x).mpr (hax ▸ ha)
  obtain ⟨s, hs⟩ := exists_continuous_factor_of_surjective f hf m hkm
  have hC : Hereditary (abelianSigmaByAbelianSigma.{u} sigma sigma') :=
    Hereditary.of_subgroupClosed_isomClosed
      (abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed
      (isomClosed (abelianSigmaByAbelianSigma sigma sigma'))
  have hle := map_proCResidualCore_le_of_continuousMonoidHom hC f
  have hkill := proCResidualCore_le_ker_of_continuousMonoidHom_to_proC hC s
    (quotient_hasOpenNormalBasisInClass sigma sigma')
  have hm : (arithmeticKernel sigma sigma' D).map q.toMonoidHom =
      arithmeticKernel sigma sigma' E := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, hle ⟨x, hx, rfl⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := hf y
      have hmx : m x = 1 := (DFunLike.congr_fun hs x).symm.trans (hkill hy)
      have hx := (QuotientGroup.eq_one_iff (N := kernel sigma sigma' D) x).mp hmx
      exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
  let e := QuotientGroup.mapContinuousMulEquivOfSurjective q hq hm hk
  refine ⟨e, fun _ => rfl, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := arithmeticMk_surjective sigma sigma' D z
  exact hbase x

/-- Restricting the first prime set and allowing any second prime set only
kills more geometric elements than the original mixed quotient. -/
theorem arithmeticMk_mixed_ker_le
    (tau : Set ℕ) (hsub : sigma ⊆ tau) :
    (MixedAbelianProSigma.arithmeticMk tau π.toMonoidHom.ker).toMonoidHom.ker ≤
      arithmeticKernel sigma sigma' π.toMonoidHom.ker := by
  have h : kernel tau Set.univ π.toMonoidHom.ker ≤ kernel sigma sigma' π.toMonoidHom.ker := by
    apply proCResidualCore_antitone
    intro A _ hA
    exact ⟨⟨hA.1.1, hA.1.2.1, fun p hp hpt => hA.1.2.2 p hp (fun h => hpt (hsub h))⟩,
      hA.1.1, fun p _ hpt => (hpt (Set.mem_univ p)).elim⟩
  rw [kernel_outer_univ_eq_mixed] at h
  intro x hx
  have hx' := (QuotientGroup.eq_one_iff
    (N := MixedAbelianProSigma.arithmeticKernel tau π.toMonoidHom.ker) x).mp hx
  obtain ⟨d, hd, rfl⟩ := hx'
  exact ⟨d, h hd, rfl⟩

end ProCGroups.Abelian.MixedAbelianProSigma.TwoPrimeSet
