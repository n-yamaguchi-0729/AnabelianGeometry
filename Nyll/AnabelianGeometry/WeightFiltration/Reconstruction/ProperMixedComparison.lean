/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianSpecializationKernelTransport
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationCriterionFibreTransport

/-! # Transport of proper specialization on the mixed and abelian quotients -/

public section

noncomputable section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- A comparison of the full specialization maps transports the mixed
finite-quotient criterion and the residue-primary abelian kernel together. -/
theorem mixedAndAbelianSpecialization_of_comparisonSquare
    {G H U V : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    (p : ℕ) [Fact p.Prime] (sigma : Set ℕ)
    (f : G →ₜ* H) (g : U →ₜ* V) (e : G ≃ₜ* U) (d : H ≃ₜ* V)
    (h : ∀ z, g (e z) = d (f z)) (hf : Function.Surjective f)
    (hc : FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma f))
    (hprim : ∀ q : ℕ, ∀ [Fact q.Prime], q ≠ p →
      Function.Injective (AbelianProPQuotient.map q f)) :
    let sp := MixedAbelianProSigma.map sigma g
    let a := TopologicalAbelianization.map g
    Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp ∧
      Function.Surjective a ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) a.ker ∧
      a.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ))
        (TopologicalAbelianization U) := by
  intro sp a
  have hg : Function.Surjective g := by
    intro v
    obtain ⟨y, rfl⟩ := d.surjective v
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨e x, h x⟩
  have hsp : Function.Surjective sp := by
    intro v
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma V) v
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨MixedAbelianProSigma.mk sigma x, map_apply_mk sigma g x⟩
  have hCrit : FiniteSpecializationFactorCriterion sp := by
    refine finiteSpecializationFactorCriterion_of_comparisonSquare
      (MixedAbelianProSigma.map sigma f) sp (MixedAbelianProSigma.congr sigma e)
        (MixedAbelianProSigma.congr sigma d) ?_ hc
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma G) z
    exact congrArg (MixedAbelianProSigma.mk sigma) (h x)
  let : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator G)
      (Subgroup.isClosed_closedCommutator G)
  let : TotallyDisconnectedSpace (TopologicalAbelianization H) :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator H)
      (Subgroup.isClosed_closedCommutator H)
  refine ⟨hsp, hCrit, TopologicalAbelianization.surjective_map_of_surjective g hg,
    abelianSpecialization_proP_ker_of_primaryComparison (TopologicalAbelianization.map f) a
      (TopologicalAbelianization.congr e) (TopologicalAbelianization.congr d) ?_ p hprim⟩
  intro z
  obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk G z
  exact congrArg (TopologicalAbelianization.mk V) (h x)

end AnabelianGeometry.WeightFiltration
