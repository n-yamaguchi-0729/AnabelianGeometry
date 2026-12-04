/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalPullbackModel
public import Nyll.ProCGroups.Abelian.SigmaMixedFiniteLift
public import Nyll.ProCGroups.Abelian.SigmaCoverImage

/-! # Identifying the first-stage comparison with the pointed pullback -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A comparison on the pointed first abelian cover is exactly the group
comparison required to lift the original finite mixed quotient. -/
theorem abelianProSigmaMap_relativeFirstStage_bijective_of_cover
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    {Q : Type (u + 1)} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [DiscreteTopology (TopologicalAbelianization Q)]
    (q : π₁ᵉᵗ(x) →ₜ* Q) (a : π₁ᵉᵗ(x ≫ f) →ₜ* TopologicalAbelianization Q)
    (ha : a.comp (fundamentalGroupHom f x) = (TopologicalAbelianization.mkₜ Q).comp q)
    (sigma : Set ℕ)
    (M : OpenNormalPullbackModel f x (OpenNormalSubgroup.ker a))
    (hM : Function.Bijective (AbelianProSigmaQuotient.map sigma
      (fundamentalGroupHom M.hom M.geometricPoint))) :
    Function.Bijective (AbelianProSigmaQuotient.map sigma
      (relativeFirstStageMap (fundamentalGroupHom f x) q a ha)) := by
  let s := fundamentalGroupHom f x
  let S := finiteFirstStage q
  let D := a.toMonoidHom.ker
  have : CompactSpace S := finiteFirstStage_compactSpace q
  have : CompactSpace D :=
    (ContinuousMonoidHom.isClosed_ker a).isClosedEmbedding_subtypeVal.compactSpace
  have hS : D.comap s.toMonoidHom = S := by
    ext z
    change a (s z) = 1 ↔ q z ∈ Subgroup.closedCommutator Q
    rw [show a (s z) = TopologicalAbelianization.mkₜ Q (q z) from DFunLike.congr_fun ha z]
    exact TopologicalAbelianization.mk_eq_one_iff
  let v := M.sourceEquiv
  let w : π₁ᵉᵗ(M.geometricPoint ≫ M.hom) ≃ₜ* D := M.targetEquiv
  let v' : π₁ᵉᵗ(M.geometricPoint) ≃ₜ* S :=
    { toMulEquiv :=
        v.toMulEquiv.trans (MulEquiv.subgroupCongr hS)
      continuous_toFun :=
        (continuous_subtype_val.comp v.continuous_toFun).subtype_mk _
      continuous_invFun := v.continuous_invFun.comp
        (continuous_subtype_val.subtype_mk _) }
  let b := fundamentalGroupHom M.hom M.geometricPoint
  let r := relativeFirstStageMap s q a ha
  have hc : r.comp (ContinuousMonoidHom.toContinuousMonoidHom v') =
      (ContinuousMonoidHom.toContinuousMonoidHom w).comp b := by
    apply ContinuousMonoidHom.ext
    intro z
    apply Subtype.ext
    exact (congrArg Subtype.val (M.commutes z)).symm
  let vₐ := AbelianProSigmaQuotient.map sigma (ContinuousMonoidHom.toContinuousMonoidHom v')
  let wₐ := AbelianProSigmaQuotient.map sigma (ContinuousMonoidHom.toContinuousMonoidHom w)
  let rₐ := AbelianProSigmaQuotient.map sigma r
  let bₐ := AbelianProSigmaQuotient.map sigma b
  have hA : rₐ.comp vₐ = wₐ.comp bₐ := by
    apply AbelianProSigmaQuotient.hom_ext
    intro z
    exact congrArg (AbelianProSigmaQuotient.mk sigma D) (DFunLike.congr_fun hc z)
  have hvs : Function.Bijective (AbelianProSigmaQuotient.map sigma
      (ContinuousMonoidHom.toContinuousMonoidHom v')) :=
    (AbelianProSigmaQuotient.congr sigma v').bijective
  have hws : Function.Bijective (AbelianProSigmaQuotient.map sigma
      (ContinuousMonoidHom.toContinuousMonoidHom w)) :=
    (AbelianProSigmaQuotient.congr sigma w).bijective
  have hcomp : Function.Bijective (wₐ.comp bₐ) := hws.comp hM
  have hcomp' : Function.Bijective (rₐ.comp vₐ) := hA.symm ▸ hcomp
  exact (Function.Bijective.of_comp_iff rₐ hvs).mp hcomp'

end AlgebraicGeometry.FiniteEtale
