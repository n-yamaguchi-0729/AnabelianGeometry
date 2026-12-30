module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.Abelian.AbelianProSigmaTorsionFree
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.SigmaFaithful
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualFiniteDescent
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualMonotonicity
public import Nyll.ProCGroups.ProC.MaximalQuotients.SubgroupComparison

/-! # Abelianizations of open subgroups of a maximal pro-Σ quotient -/

@[expose] public section

noncomputable section

namespace ProCGroups

open Abelian ProC
open AbFaithfulness

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- The canonical equivalence interchanging pro-Σ quotient and abelianization. -/
def abelianProSigmaResidualAbelianization (sigma : Set ℕ) :
    AbelianProSigmaQuotient sigma G ≃ₜ*
      TopologicalAbelianization (G ⧸ proCResidualCore (FiniteGroupClass.sigmaGroup sigma) G) := by
  let R := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) G
  let : IsClosed (R : Set G) := proCResidualCore_isClosed _ _
  let q := sigmaAbelianizationProjection sigma G
  let h := residualAbelianization_hasOpenNormalBasisInClass (sigma := sigma) G
  let f := AbelianProSigmaQuotient.lift sigma q h
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_one f.toMonoidHom).mpr
    intro a ha
    obtain ⟨x, rfl⟩ := AbelianProSigmaQuotient.surjective_mk sigma G a
    change f (AbelianProSigmaQuotient.mk sigma G x) = 1 at ha
    rw [AbelianProSigmaQuotient.lift_apply_mk] at ha
    exact (sigmaAbelianizationProjection_eq_one_iff sigma G x).mp ha
  · intro a
    obtain ⟨z, rfl⟩ := TopologicalAbelianization.surjective_mk (G ⧸ R) a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R z
    exact ⟨AbelianProSigmaQuotient.mk sigma G x,
      AbelianProSigmaQuotient.lift_apply_mk sigma q h x⟩

namespace FiniteStepSolvableQuotients

variable {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

/-- The maximal pro-Σ quotient of an ab-torsion-free group is ab-torsion-free. -/
theorem IsAbTorsionFree.of_maximalProSigmaQuotient
    (sigma : Set ℕ) (f : G →ₜ* Q)
    (hf : IsMaximalProCQuotient (FiniteGroupClass.sigmaGroup sigma) f.toMonoidHom)
    (hG : IsAbTorsionFree G) : IsAbTorsionFree Q := by
  intro H
  let V : OpenSubgroup G := H.comap f.toMonoidHom f.continuous
  let : CompactSpace (V : Subgroup G) := V.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let e := residualQuotientPreimageContinuousMulEquiv
    (FiniteGroupClass.sigmaGroup_fullFormation sigma) f hf (H : Subgroup Q) H.isClosed
  let : IsMulTorsionFree (AbelianProSigmaQuotient sigma (V : Subgroup G)) :=
    isMulTorsionFree_abelianProSigmaQuotient sigma (hG V)
  let a := abelianProSigmaResidualAbelianization (G := (V : Subgroup G)) sigma
  exact (a.trans
    (TopologicalAbelianization.congr e)).isMulTorsionFree

private theorem sigma_action_injective_of_residual_preimage
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma')
    (f : G →ₜ* Q)
    (hf : IsMaximalProCQuotient (FiniteGroupClass.sigmaGroup sigma') f.toMonoidHom)
    (N : OpenNormalSubgroup Q)
    (hN : Function.Injective (residualAbelianizationQuotientConjugation
      (FiniteGroupClass.sigmaGroup_fullFormation sigma)
      ((N : Subgroup Q).comap f.toMonoidHom) (N.isClosed.preimage f.continuous))) :
    Function.Injective (residualAbelianizationQuotientConjugation
      (FiniteGroupClass.sigmaGroup_fullFormation sigma) (N : Subgroup Q) N.isClosed) := by
  let C := FiniteGroupClass.sigmaGroup_fullFormation sigma
  let U := (N : Subgroup Q).comap f.toMonoidHom
  let hU : IsClosed (U : Set G) := N.isClosed.preimage f.continuous
  let : CompactSpace U := hU.isClosedEmbedding_subtypeVal.compactSpace
  let fN : U →ₜ* (N : Subgroup Q) := ContinuousMonoidHom.restrictPreimage f N
  have hfN : Function.Surjective fN :=
    ContinuousMonoidHom.restrictPreimage_surjective f hf.surjective_π N
  have hker : fN.toMonoidHom.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup sigma) U := by
    rw [← proCResidualCore_preimage_eq_ker
      (FiniteGroupClass.sigmaGroup_fullFormation sigma') f hf (N : Subgroup Q) N.isClosed]
    exact proCResidualCore_antitone (fun {_} _ h => FiniteGroupClass.sigmaGroup_mono hsub h)
  let RN := proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (N : Subgroup Q)
  let : IsClosed (RN : Set (N : Subgroup Q)) := proCResidualCore_isClosed _ _
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2
    (residualQuotientMap C.hereditary fN).toMonoidHom
    (residualQuotientMap C.hereditary fN).continuous
    ⟨(residualQuotientMap_injective_iff_ker_le C fN hfN).mpr hker,
      residualQuotientMap_surjective C.hereditary fN hfN⟩
  have he (n : U) :
      e (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) U) n) =
        QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) (N : Subgroup Q))
          (fN n) := by
    rw [show e _ = _ from ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2_apply
      (residualQuotientMap C.hereditary fN).toMonoidHom _ _ _]
    exact residualQuotientMap_apply_mk C.hereditary fN n
  refine (residualAbelianizationQuotientConjugation_injective_iff C (N : Subgroup Q)
    N.isClosed).mpr ?_
  intro q hq hact
  obtain ⟨g, rfl⟩ := hf.surjective_π q
  have hg : g ∉ U := hq
  apply (residualAbelianizationQuotientConjugation_injective_iff C U hU).mp hN g hg
  apply MulEquiv.ext
  intro a
  obtain ⟨b, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective
    (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) U) b
  let a := TopologicalAbelianization.mk _
    (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.sigmaGroup sigma) U) n)
  change TopologicalAbelianization.congr
    (residualQuotientConjugationContinuousMulEquiv C U hU g) a = a
  simp only [a, TopologicalAbelianization.congr_apply_mk,
    residualQuotientConjugationContinuousMulEquiv_apply_mk]
  apply (TopologicalAbelianization.congr e).injective
  simp only [TopologicalAbelianization.congr_apply_mk, he]
  have hc : fN (MulAut.conjNormal g n) = MulAut.conjNormal (f g) (fN n) := by
    apply Subtype.ext
    change f (g * (n : G) * g⁻¹) = f g * f (n : G) * (f g)⁻¹
    rw [map_mul, map_mul, map_inv]
  rw [hc]
  let b := TopologicalAbelianization.mk _ (QuotientGroup.mk' RN (fN n))
  have h := DFunLike.congr_fun hact b
  change TopologicalAbelianization.congr
    (residualQuotientConjugationContinuousMulEquiv C (N : Subgroup Q) N.isClosed (f g)) b = b at h
  simpa only [b, RN, TopologicalAbelianization.congr_apply_mk,
    residualQuotientConjugationContinuousMulEquiv_apply_mk] using h

/-- Passing to the maximal pro-Σ′ quotient preserves Σ-abelianization
faithfulness when Σ is contained in Σ′. -/
theorem IsSigmaAbFaithful.of_maximalProSigmaQuotient
    (sigma sigma' : Set ℕ) (hsub : sigma ⊆ sigma')
    (f : G →ₜ* Q)
    (hf : IsMaximalProCQuotient (FiniteGroupClass.sigmaGroup sigma') f.toMonoidHom)
    (hG : IsSigmaAbFaithful sigma G) : IsSigmaAbFaithful sigma Q := by
  intro H N
  let : CompactSpace (H : Subgroup Q) := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let V : OpenSubgroup G := H.comap f.toMonoidHom f.continuous
  let : CompactSpace (V : Subgroup G) := V.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let fV : (V : Subgroup G) →ₜ* (H : Subgroup Q) :=
    ContinuousMonoidHom.restrictPreimage f H
  let hV := hf.restrictPreimage (FiniteGroupClass.sigmaGroup_fullFormation sigma') f H
  let N' := OpenNormalSubgroup.comap fV.toMonoidHom fV.continuous N
  exact sigma_action_injective_of_residual_preimage sigma sigma' hsub fV hV N (hG V N')

end FiniteStepSolvableQuotients
end ProCGroups
