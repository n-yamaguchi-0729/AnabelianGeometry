/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationFiniteCriterionTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.SpecializationActualFirstStage
public import Nyll.ProCGroups.Abelian.SigmaMixedBijectiveFromFirstStage

/-! # Mixed specialization by comparing the actual first-stage covers -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- A surjection on fundamental groups that compares full abelianizations
and abelian pro-Sigma quotients of the pointed Galois pullbacks gives the
mixed quotient bijection and the finite specialization criterion. -/
theorem mixedMap_bijective_and_finiteCriterion_of_galois_coverComparison
    {X U : Scheme} [ConnectedSpace X] [ConnectedSpace U]
    (g : X ⟶ U) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (sigma : Set ℕ) (hg : Function.Surjective (fundamentalGroupHom g x))
    (hAb : Function.Injective (AbelianProSigmaQuotient.map Set.univ (fundamentalGroupHom g x)))
    (hCover : ∀ (V : FiniteEtale U) [IsGalois V] {W : Scheme}
      (a : W ⟶ V.left) (b : W ⟶ X), IsPullback a b V.hom g →
      ∀ z : Spec (.of Ω) ⟶ W,
        Function.Injective (AbelianProSigmaQuotient.map sigma (fundamentalGroupHom a z))) :
    Function.Bijective (MixedAbelianProSigma.map sigma (fundamentalGroupHom g x)) ∧
      FiniteSpecializationFactorCriterion (MixedAbelianProSigma.map sigma
        (fundamentalGroupHom g x)) := by
  let s := fundamentalGroupHom g x
  have hStage (N : OpenNormalSubgroup π₁ᵉᵗ(x ≫ g))
      (_ : Subgroup.closedCommutator π₁ᵉᵗ(x ≫ g) ≤ N.toSubgroup) :
      (ContinuousMonoidHom.restrictPreimage s N.toSubgroup).ker ≤
        AbelianProSigmaQuotient.kernel sigma (N.toSubgroup.comap s.toMonoidHom) := by
    apply restrictPreimage_ker_le_abelianProSigmaResidual_of_coverBaseChange g x hg N sigma
    intro V hV W a b h z q hq
    let : IsGalois V := hV
    apply (AbelianProSigmaQuotient.mem_kernel sigma _).mpr
    apply hCover V a b h z
    rw [AbelianProSigmaQuotient.map_apply_mk, show fundamentalGroupHom a z q = 1 from hq,
      map_one, map_one]
  have hMap : (MixedAbelianProSigma.map sigma s).comp (MixedAbelianProSigma.mk sigma) =
      (MixedAbelianProSigma.mk sigma).comp s :=
    ContinuousMonoidHom.ext fun v => MixedAbelianProSigma.map_apply_mk sigma s v
  exact ⟨bijective_mixed_map_of_firstStageAbelianResidual sigma s hg hAb hStage,
    finiteSpecializationFactorCriterion_of_firstStageAbelianResidual sigma s hg hStage
      (MixedAbelianProSigma.map sigma s) hMap⟩

universe u

/-- Two bijective geometric fibre maps identify the mixed quotients through
the pointed comparison on the model and transport the finite criterion. -/
theorem exists_mixedSpecialization_of_bijective_fibreMaps
    {A B T S : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [CompactSpace T] [T2Space T] [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [CompactSpace S] [T2Space S]
    (sigma : Set ℕ) (g : A →ₜ* T) (b : B →ₜ* S) (e : T ≃ₜ* S) :
    let mη := MixedAbelianProSigma.map sigma g
    let mₛ := MixedAbelianProSigma.map sigma b
    let E := MixedAbelianProSigma.congr sigma e
    Function.Bijective mη → Function.Bijective mₛ → FiniteSpecializationFactorCriterion mη →
    ∃ sp : MixedAbelianProSigma.Quotient (G := A) sigma ≃ₜ*
        MixedAbelianProSigma.Quotient (G := B) sigma,
      mₛ.comp (ContinuousMonoidHom.toContinuousMonoidHom sp) =
        (ContinuousMonoidHom.toContinuousMonoidHom E).comp mη ∧
      FiniteSpecializationFactorCriterion (ContinuousMonoidHom.toContinuousMonoidHom sp) := by
  intro mη mₛ E hη hₛ hc
  let a := ContinuousMulEquiv.ofBijectiveCompactToT2 mη.toMonoidHom mη.continuous_toFun hη
  let d := ContinuousMulEquiv.ofBijectiveCompactToT2 mₛ.toMonoidHom mₛ.continuous_toFun hₛ
  let sp := a.trans (E.trans d.symm)
  refine ⟨sp, ?_, finiteSpecializationFactorCriterion_postcomp_equiv mη (E.trans d.symm) hc⟩
  apply ContinuousMonoidHom.ext
  intro v
  exact d.apply_symm_apply (E (a v))

end AnabelianGeometry.WeightFiltration
