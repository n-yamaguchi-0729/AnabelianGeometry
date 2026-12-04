/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.SpecializationKernelFormula

/-! # Transporting the specialization criterion and intersection -/

@[expose] public section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u

/-- Identifying the target by a continuous isomorphism preserves the
finite-quotient criterion for the same specialization. -/
theorem finiteSpecializationFactorCriterion_postcomp_equiv
    {X Y Z : Type u}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    (sp : X →ₜ* Y) (e : Y ≃ₜ* Z) (hc : FiniteSpecializationFactorCriterion sp) :
    FiniteSpecializationFactorCriterion
      ((ContinuousMonoidHom.toContinuousMonoidHom e).comp sp) := by
  let E := ContinuousMonoidHom.toContinuousMonoidHom e
  let S := E.comp sp
  have hker : (TopologicalAbelianization.map S).ker = (TopologicalAbelianization.map sp).ker := by
    rw [TopologicalAbelianization.map_comp]
    ext z
    change TopologicalAbelianization.congr e (TopologicalAbelianization.map sp z) = 1 ↔ _
    exact map_eq_one_iff (TopologicalAbelianization.congr e)
      (TopologicalAbelianization.congr e).injective
  intro Q _ _ _ _ _ f hf
  change (∃ g : Z →ₜ* Q, g.comp S = f) ↔
    (TopologicalAbelianization.map S).ker ≤ (TopologicalAbelianization.map f).ker
  rw [hker]
  constructor
  · rintro ⟨g, hg⟩
    exact (hc Q f hf).mp ⟨g.comp E, hg⟩
  · intro h
    obtain ⟨g, hg⟩ := (hc Q f hf).mpr h
    refine ⟨g.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm),
      ContinuousMonoidHom.ext fun z => ?_⟩
    change g (e.symm (e (sp z))) = f z
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun hg z

/-- The finite-quotient criterion implies the intersection description
on the original source for each transported specialization. -/
theorem ker_eq_sInf_of_finiteSpecializationFactorCriterion
    {X Y : Type u}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    (sp : X →ₜ* Y) (hs : Function.Surjective sp) (hc : FiniteSpecializationFactorCriterion sp) :
    sp.ker = sInf {N : Subgroup X | ∃ U : OpenNormalSubgroup X, (U : Subgroup X) = N ∧
      (TopologicalAbelianization.map sp).ker ≤
        (TopologicalAbelianization.map U.quotientProj).ker} := by
  refine ker_eq_sInf_openNormal_over_abelianization sp hs ?_
  intro U hU z hz
  obtain ⟨g, hg⟩ := (hc _ U.quotientProj U.quotientProj_surjective).mpr hU
  apply OpenNormalSubgroup.quotientProj_eq_one_iff.mp
  have h := DFunLike.congr_fun hg z
  change g (sp z) = U.quotientProj z at h
  rw [show sp z = 1 from hz, map_one] at h
  exact h.symm

/-- The finite criterion makes an injective abelian specialization detect the
whole mixed kernel. In residue characteristic zero this yields injectivity of
the original mixed specialization. -/
theorem injective_of_finiteSpecializationFactorCriterion
    {X Y : Type u}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    (sp : X →ₜ* Y) (hs : Function.Surjective sp) (hc : FiniteSpecializationFactorCriterion sp)
    (hab : Function.Injective (TopologicalAbelianization.map sp)) : Function.Injective sp := by
  have hAbKer := (MonoidHom.ker_eq_bot_iff (TopologicalAbelianization.map sp).toMonoidHom).2 hab
  apply (MonoidHom.ker_eq_bot_iff sp.toMonoidHom).1
  apply le_antisymm _ bot_le
  intro z hz
  apply Subgroup.mem_bot.mpr
  apply ProfiniteGrp.eq_one_of_mem_all_openNormalSubgroups
  intro U
  have hl : (TopologicalAbelianization.map sp).ker ≤
      (TopologicalAbelianization.map U.quotientProj).ker :=
    hAbKer ▸ bot_le
  have hInter := ker_eq_sInf_of_finiteSpecializationFactorCriterion sp hs hc
  exact (hInter.le.trans (sInf_le ⟨U, rfl, hl⟩)) hz

end AnabelianGeometry.WeightFiltration
