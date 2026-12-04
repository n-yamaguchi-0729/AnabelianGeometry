module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ZeroBoundaryTypeTest
public import Nyll.ProCGroups.Abelian.CyclicCharacterKernel
public import Nyll.AnabelianGeometry.WeightFiltration.TameCurveWeightRank

/-!
# The chosen cyclic quotient in the actual tame type test

The genus supplies a quotient, and the original inverse image of its kernel has the
prescribed rank. The compactification ranks recover the numerical type; identifying their
kernel with the intrinsic arithmetic weight is separate.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open ProCGroups ProCGroups.Abelian EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

local instance cyclicType_openNormal_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : OpenNormalSubgroup G) : CompactSpace U.toSubgroup :=
  isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact

/-- The numerical genus and positive boundary are recovered from the actual tame
compactification kernel and quotient ranks. -/
theorem tame_compactification_type_recovery
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    let L := tameCompactificationLinearMap M j p hp xi
    let a := Module.finrank ℤ_[p]
      (Additive (AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi))) ⧸ L.ker)
    let b := Module.finrank ℤ_[p] L.ker
    genusFF K F = a / 2 ∧ b = Nat.card (M.openBoundaryPlaces j) - 1 ∧
      (0 < b → Nat.card (M.openBoundaryPlaces j) = b + 1) := by
  intro L a b
  obtain ⟨ha, hb⟩ := tame_compactification_kernel_quotient_finrank M j p hp xi
  change a = 2 * genusFF K F at ha
  change b = Nat.card (M.openBoundaryPlaces j) - 1 at hb
  exact ⟨by omega, hb, by omega⟩

/-- For either remaining boundary count, every chosen quotient has exactly the
stated rank on its original inverse-image subgroup. -/
theorem tame_chosen_prime_character_kernel_finrank
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) ≤ 1)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) :
    let Ω := SeparableClosure X.functionField
    let xi := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
      X.fromSpecStalk (genericPoint X)
    ∀ (χ : AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi)) →ₜ* Multiplicative (ZMod p)),
      Function.Surjective χ →
      Module.finrank ℤ_[p]
        (Additive (AbelianProPQuotient p (abelianPrimeCharacterKernel p χ).toSubgroup)) =
          if Nat.card (M.openBoundaryPlaces j) = 0 then
            2 + 2 * p * (genusFF K F - 1)
          else 1 + p * (2 * genusFF K F - 1) := by
  intro Ω xi χ hχ
  have hi := abelianPrimeCharacterKernel_index p χ hχ
  by_cases hz : Nat.card (M.openBoundaryPlaces j) = 0
  · rw [ite_eq_left hz]
    exact zero_boundary_tame_openNormal_index_prime_finrank M hg j hz p hp
      (abelianPrimeCharacterKernel p χ) hi
  · rw [ite_eq_right hz]
    have ho : Nat.card (M.openBoundaryPlaces j) = 1 := by omega
    obtain ⟨ε⟩ := M.nonempty_rationalPoint
    exact one_boundary_tame_openNormal_index_prime_finrank M ε hg j hj ho p hp
      (abelianPrimeCharacterKernel p χ) hi

/-- The two rank values are distinct for every prime and every positive genus. -/
theorem cyclic_type_test_ranks_ne (p g : ℕ) [Fact p.Prime] (hg : 1 ≤ g) :
    2 + 2 * p * (g - 1) ≠ 1 + p * (2 * g - 1) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hg₁ : g - 1 + 1 = g := Nat.sub_add_cancel hg
  have hg₂ : 2 * g - 1 + 1 = 2 * g := Nat.sub_add_cancel (by omega)
  nlinarith

/-- With zero compactification-kernel rank, hyperbolicity supplies the chosen
quotient and its exact rank test; quotient existence is proved internally. -/
theorem exists_tame_type_test_quotient
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hhyperbolic : 0 < 2 * (genusFF K F : ℤ) - 2 + Nat.card (M.openBoundaryPlaces j))
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) :
    let Ω := SeparableClosure X.functionField
    let xi := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
      X.fromSpecStalk (genericPoint X)
    Module.finrank ℤ_[p] (tameCompactificationLinearMap M j p hp xi).ker = 0 →
      ∃ χ : AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi)) →ₜ* Multiplicative (ZMod p),
        Function.Surjective χ ∧
        Module.finrank ℤ_[p]
          (Additive (AbelianProPQuotient p (abelianPrimeCharacterKernel p χ).toSubgroup)) =
            if Nat.card (M.openBoundaryPlaces j) = 0 then
              2 + 2 * p * (genusFF K F - 1)
            else 1 + p * (2 * genusFF K F - 1) := by
  intro Ω xi hb
  have hkernel := (tame_compactification_kernel_quotient_finrank M j p hp xi).2
  rw [hb] at hkernel
  have hr : Nat.card (M.openBoundaryPlaces j) ≤ 1 := by omega
  have hg : 1 ≤ genusFF K F := by omega
  obtain ⟨χ, hχ⟩ := exists_surjective_prime_character_tameAbelianProP_curve M j p hp hg xi
  exact ⟨χ, hχ, tame_chosen_prime_character_kernel_finrank M hg j hj hr p hp χ hχ⟩

end AnabelianGeometry.WeightFiltration
